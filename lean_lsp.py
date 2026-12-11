"""Persistent warm Lean 4 LSP server pool (``lake env lean --server``).

Keeps Mathlib loaded in RAM across incremental edits so ``lean_check``, ``lean_goal``,
and ``hover`` return in ~0.2-2 seconds after the initial import.
"""

from __future__ import annotations

import atexit
import concurrent.futures
import json
import logging
import re
import subprocess
import threading
import time
from dataclasses import dataclass, field
from typing import Any, Optional

from .runner import LeanRunner, load_runner_config

logger = logging.getLogger(__name__)

_SORRY_DIAG_RE = re.compile(r"declaration uses [`']sorry[`']|\bsorryAx\b", re.IGNORECASE)
_SEVERITY_NAMES = {1: "error", 2: "warning", 3: "info", 4: "hint"}


def _clean_rel_path(rel_path: str) -> str:
    norm = (rel_path or "src/Main.lean").replace("\\", "/").strip().lstrip("/")
    parts = [p for p in norm.split("/") if p]
    if not parts or any(p in (".", "..") for p in parts):
        raise ValueError(f"Unsafe relative path: {rel_path!r}")
    return "/".join(parts)


@dataclass
class _DocState:
    version: int = 0
    text: str = ""
    diagnostics: list[dict[str, Any]] = field(default_factory=list)
    done_event: threading.Event = field(default_factory=threading.Event)
    completed_version: int = 0
    sync_lock: threading.Lock = field(default_factory=threading.Lock)


class LeanLspSession:
    """One persistent ``lake env lean --server`` process bound to a workspace."""

    def __init__(self, workspace_path: str, runner: LeanRunner):
        self.workspace_path = workspace_path.rstrip("/")
        self.runner = runner
        self.last_used = time.monotonic()
        self._write_lock = threading.Lock()
        self._state_lock = threading.Lock()
        self._next_id = 1
        self._pending: dict[int, concurrent.futures.Future[dict[str, Any]]] = {}
        self._docs: dict[str, _DocState] = {}
        self._closed = False
        self._stderr_tail: list[str] = []

        self._proc = self.runner.spawn_bash(
            'export PATH="$(lean --print-prefix 2>/dev/null)/bin:$PATH"\nexec lake env lean --server',
            cwd=self.workspace_path,
        )
        self._reader = threading.Thread(target=self._read_loop, name="lean-lsp-reader", daemon=True)
        self._err_reader = threading.Thread(target=self._stderr_loop, name="lean-lsp-stderr", daemon=True)
        self._reader.start()
        self._err_reader.start()
        self._initialize()

    @property
    def alive(self) -> bool:
        return not self._closed and self._proc.poll() is None

    def _stderr_loop(self) -> None:
        stream = self._proc.stderr
        if stream is None:
            return
        try:
            for raw in iter(stream.readline, b""):
                line = raw.decode("utf-8", errors="replace").rstrip()
                if line:
                    self._stderr_tail.append(line)
                    if len(self._stderr_tail) > 40:
                        self._stderr_tail.pop(0)
        except Exception:
            pass

    def _send(self, payload: dict[str, Any]) -> None:
        if not self.alive or self._proc.stdin is None:
            raise RuntimeError(f"Lean LSP server is not running ({'; '.join(self._stderr_tail[-3:])})")
        body = json.dumps(payload).encode("utf-8")
        frame = f"Content-Length: {len(body)}\r\n\r\n".encode("ascii") + body
        with self._write_lock:
            self._proc.stdin.write(frame)
            self._proc.stdin.flush()

    def _request(self, method: str, params: dict[str, Any], timeout: float = 30.0) -> dict[str, Any]:
        with self._state_lock:
            req_id = self._next_id
            self._next_id += 1
            fut: concurrent.futures.Future[dict[str, Any]] = concurrent.futures.Future()
            self._pending[req_id] = fut
        self._send({"jsonrpc": "2.0", "id": req_id, "method": method, "params": params})
        try:
            return fut.result(timeout=timeout)
        except Exception:
            with self._state_lock:
                self._pending.pop(req_id, None)
            raise

    def _initialize(self) -> None:
        self._request(
            "initialize",
            {
                "processId": None,
                "rootUri": f"file://{self.workspace_path}",
                "capabilities": {},
            },
            timeout=60.0,
        )
        self._send({"jsonrpc": "2.0", "method": "initialized", "params": {}})

    def _read_exact(self, n: int) -> bytes:
        assert self._proc.stdout is not None
        chunks: list[bytes] = []
        remaining = n
        while remaining > 0:
            chunk = self._proc.stdout.read(remaining)
            if not chunk:
                raise EOFError("Lean LSP stdout closed")
            chunks.append(chunk)
            remaining -= len(chunk)
        return b"".join(chunks)

    def _read_message(self) -> dict[str, Any]:
        assert self._proc.stdout is not None
        headers: dict[str, str] = {}
        while True:
            line = self._proc.stdout.readline()
            if not line:
                raise EOFError("Lean LSP stdout closed")
            decoded = line.decode("ascii", errors="replace").strip()
            if decoded == "":
                if headers:
                    break
                continue
            if ":" in decoded:
                k, v = decoded.split(":", 1)
                headers[k.strip().lower()] = v.strip()
        length = int(headers["content-length"])
        body = self._read_exact(length)
        return json.loads(body.decode("utf-8", errors="replace"))

    def _read_loop(self) -> None:
        try:
            while not self._closed:
                msg = self._read_message()
                self._handle_message(msg)
        except EOFError:
            pass
        except Exception:
            logger.debug("Lean LSP read loop ended", exc_info=True)
        finally:
            with self._state_lock:
                err = RuntimeError(
                    f"Lean LSP server exited (rc={self._proc.poll()}; {'; '.join(self._stderr_tail[-3:])})"
                )
                for fut in self._pending.values():
                    if not fut.done():
                        fut.set_exception(err)
                self._pending.clear()
                for doc in self._docs.values():
                    doc.done_event.set()

    def _handle_message(self, msg: dict[str, Any]) -> None:
        if "id" in msg and "method" in msg:
            # Server-to-client request (e.g. workspace/inlayHint/refresh): reply cleanly so server never blocks.
            try:
                self._send({"jsonrpc": "2.0", "id": msg["id"], "result": None})
            except Exception:
                pass
            return

        if "id" in msg and "method" not in msg:
            req_id = msg["id"]
            with self._state_lock:
                fut = self._pending.pop(req_id, None)
            if fut is not None and not fut.done():
                fut.set_result(msg)
            return

        method = msg.get("method")
        params = msg.get("params") or {}
        if method == "textDocument/publishDiagnostics":
            uri = params.get("uri")
            ver = params.get("version")
            if uri:
                with self._state_lock:
                    doc = self._docs.get(uri)
                    if doc is not None and (ver is None or int(ver) == doc.version):
                        doc.diagnostics = list(params.get("diagnostics") or [])

    def _uri_for(self, rel_path: str) -> str:
        clean = _clean_rel_path(rel_path)
        return f"file://{self.workspace_path}/{clean}"

    def sync_document(self, rel_path: str, text: str, timeout: float = 90.0) -> tuple[str, list[dict[str, Any]], int]:
        """Open or update a document and block via ``textDocument/waitForDiagnostics`` until version finishes."""
        t0 = time.monotonic()
        self.last_used = t0
        uri = self._uri_for(rel_path)
        with self._state_lock:
            doc = self._docs.get(uri)
            if doc is None:
                doc = _DocState()
                self._docs[uri] = doc

        # Serialize open/change/wait per document URI so concurrent calls on the same file
        # never send didChange before didOpen or cross-contaminate diagnostics/cache state,
        # while checks on distinct files remain parallel.
        with doc.sync_lock:
            with self._state_lock:
                if doc.version > 0 and doc.text == text and doc.completed_version == doc.version:
                    elapsed_ms = int((time.monotonic() - t0) * 1000)
                    return uri, list(doc.diagnostics), elapsed_ms
                is_new = doc.version == 0
                version = doc.version + 1
                doc.version = version
                doc.text = text
                doc.diagnostics = []

            try:
                if is_new:
                    self._send(
                        {
                            "jsonrpc": "2.0",
                            "method": "textDocument/didOpen",
                            "params": {
                                "textDocument": {
                                    "uri": uri,
                                    "languageId": "lean4",
                                    "version": version,
                                    "text": text,
                                }
                            },
                        }
                    )
                else:
                    self._send(
                        {
                            "jsonrpc": "2.0",
                            "method": "textDocument/didChange",
                            "params": {
                                "textDocument": {"uri": uri, "version": version},
                                "contentChanges": [{"text": text}],
                            },
                        }
                    )
            except Exception:
                if is_new:
                    with self._state_lock:
                        doc.version = 0
                        doc.text = ""
                raise

            try:
                self._request(
                    "textDocument/waitForDiagnostics",
                    {"uri": uri, "version": version},
                    timeout=timeout,
                )
            except concurrent.futures.TimeoutError as exc:
                raise TimeoutError(f"Lean LSP elaboration timed out after {timeout:.0f}s for {rel_path}") from exc

            elapsed_ms = int((time.monotonic() - t0) * 1000)
            if not self.alive:
                raise RuntimeError(f"Lean LSP server exited while checking {rel_path}")
            with self._state_lock:
                if doc.version == version:
                    doc.completed_version = version
                diags = list(doc.diagnostics)
            return uri, diags, elapsed_ms

    def check_code(self, rel_path: str, text: str, timeout: float = 90.0) -> dict[str, Any]:
        uri, raw_diags, elapsed_ms = self.sync_document(rel_path, text, timeout=timeout)
        formatted: list[dict[str, Any]] = []
        error_count = 0
        warning_count = 0
        sorry_count = 0
        for d in raw_diags:
            sev = int(d.get("severity") or 1)
            msg = str(d.get("message") or "").strip()
            rng = d.get("range") or {}
            start = rng.get("start") or {}
            end = rng.get("end") or {}
            if sev == 1:
                error_count += 1
            elif sev == 2:
                warning_count += 1
            if _SORRY_DIAG_RE.search(msg):
                sorry_count += 1
            formatted.append(
                {
                    "severity": sev,
                    "severity_name": _SEVERITY_NAMES.get(sev, "info"),
                    "line": int(start.get("line", 0)) + 1,
                    "col": int(start.get("character", 0)) + 1,
                    "end_line": int(end.get("line", 0)) + 1,
                    "end_col": int(end.get("character", 0)) + 1,
                    "message": msg,
                }
            )
        return {
            "rel_path": _clean_rel_path(rel_path),
            "ok": error_count == 0 and sorry_count == 0,
            "compiles": error_count == 0,
            "error_count": error_count,
            "warning_count": warning_count,
            "sorry_count": sorry_count,
            "diagnostics": formatted,
            "elapsed_ms": elapsed_ms,
        }

    def get_goal(
        self,
        rel_path: str,
        line: int,
        character: int,
        *,
        text: Optional[str] = None,
        include_hover: bool = False,
        timeout: float = 30.0,
    ) -> dict[str, Any]:
        """Query tactic goal, term goal, and optional hover at 1-indexed (line, character)."""
        self.last_used = time.monotonic()
        if text is not None:
            uri, _, _ = self.sync_document(rel_path, text, timeout=max(timeout, 60.0))
        else:
            uri = self._uri_for(rel_path)
            with self._state_lock:
                doc = self._docs.get(uri)
                need_open = doc is None or doc.version == 0
            if need_open:
                disk_text = self.runner.read_text(f"{self.workspace_path}/{_clean_rel_path(rel_path)}")
                uri, _, _ = self.sync_document(rel_path, disk_text, timeout=max(timeout, 60.0))

        pos = {"line": max(0, int(line) - 1), "character": max(0, int(character) - 1)}
        params = {"textDocument": {"uri": uri}, "position": pos}
        goal_resp = self._request("$/lean/plainGoal", params, timeout=timeout)
        term_resp = self._request("$/lean/plainTermGoal", params, timeout=timeout)

        goal_result = goal_resp.get("result") or {}
        term_result = term_resp.get("result") or {}
        out: dict[str, Any] = {
            "rel_path": _clean_rel_path(rel_path),
            "line": int(line),
            "col": int(character),
            "goals": goal_result.get("goals") or [],
            "rendered": goal_result.get("rendered") or "",
            "term_goal": term_result.get("goal") or "",
        }
        if include_hover:
            hover_resp = self._request("textDocument/hover", params, timeout=timeout)
            hover_res = hover_resp.get("result") or {}
            contents = hover_res.get("contents")
            if isinstance(contents, dict):
                out["hover"] = str(contents.get("value") or "")
            elif isinstance(contents, str):
                out["hover"] = contents
            else:
                out["hover"] = ""
        return out

    def close(self) -> None:
        self._closed = True
        try:
            if self._proc.poll() is None:
                self._proc.terminate()
                try:
                    self._proc.wait(timeout=3)
                except subprocess.TimeoutExpired:
                    self._proc.kill()
        except Exception:
            pass


class LeanLspPool:
    """Thread-safe pool of warm Lean LSP servers keyed by workspace path."""

    def __init__(self, max_sessions: int = 2):
        self._max_sessions = max_sessions
        self._lock = threading.Lock()
        self._sessions: dict[str, LeanLspSession] = {}

    def get(self, workspace_path: str, runner: Optional[LeanRunner] = None) -> LeanLspSession:
        key = workspace_path.rstrip("/")
        with self._lock:
            existing = self._sessions.get(key)
            if existing is not None and existing.alive:
                existing.last_used = time.monotonic()
                return existing
            if existing is not None:
                existing.close()
                self._sessions.pop(key, None)

            while len(self._sessions) >= self._max_sessions:
                oldest_key = min(self._sessions, key=lambda k: self._sessions[k].last_used)
                self._sessions.pop(oldest_key).close()

            session = LeanLspSession(key, runner or LeanRunner(load_runner_config()))
            self._sessions[key] = session
            return session

    def reset_workspace(self, workspace_path: str) -> None:
        key = workspace_path.rstrip("/")
        with self._lock:
            sess = self._sessions.pop(key, None)
        if sess is not None:
            sess.close()

    def active_workspaces(self) -> list[str]:
        with self._lock:
            return [k for k, s in self._sessions.items() if s.alive]

    def shutdown_all(self) -> None:
        with self._lock:
            items = list(self._sessions.values())
            self._sessions.clear()
        for sess in items:
            sess.close()


_GLOBAL_POOL = LeanLspPool(max_sessions=2)
atexit.register(_GLOBAL_POOL.shutdown_all)


def get_lsp_pool() -> LeanLspPool:
    return _GLOBAL_POOL
