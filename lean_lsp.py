"""Persistent warm Lean 4 LSP server pool (``lake serve``).

Keeps Mathlib loaded in RAM across incremental edits so ``lean_check``, ``lean_goal``,
and ``hover`` return in ~0.2-2 seconds after the initial import.
"""

from __future__ import annotations

import atexit
import concurrent.futures
import inspect
import json
import logging
import os
import re
import signal
import subprocess
import threading
import time
from dataclasses import dataclass, field
from typing import Any, Optional

from .runner import LeanRunner, load_runner_config, sandbox_shell_prelude

logger = logging.getLogger(__name__)

_SORRY_DIAG_RE = re.compile(r"declaration uses [`']sorry[`']|\bsorryAx\b", re.IGNORECASE)
_STALE_IMPORTS_BANNER = "Imports are out of date"
_SEVERITY_NAMES = {1: "error", 2: "warning", 3: "info", 4: "hint"}
_DEFAULT_MAX_OPEN_DOCS = 4
_MAX_DIAG_MESSAGE_CHARS = 600
_MAX_GOAL_TEXT_CHARS = 1200


def _truncate_text(text: str, limit: int) -> str:
    return text[:limit] + "…" if len(text) > limit else text


def _dedup_rendered_goal(goals: list[str], rendered: str) -> str:
    """Return bounded ``rendered`` goal text, or ``""`` when it duplicates ``goals``."""
    text = (rendered or "").strip()
    if not text:
        return ""
    if goals:
        norm_goals = [str(g).strip() for g in goals if str(g).strip()]
        joined = "\n\n".join(norm_goals)
        joined_single = "\n".join(norm_goals)
        if text in (joined, joined_single):
            return ""
        fenced_blocks = re.findall(r"```[^\n]*\n(.*?)\n```", text, flags=re.DOTALL)
        if fenced_blocks:
            stripped_blocks = [b.strip() for b in fenced_blocks if b.strip()]
            remainder = re.sub(r"```[^\n]*\n.*?\n```", "", text, flags=re.DOTALL).strip()
            if not remainder and (
                stripped_blocks == norm_goals
                or "\n\n".join(stripped_blocks) in (joined, joined_single)
            ):
                return ""
    return _truncate_text(text, _MAX_GOAL_TEXT_CHARS)


def _clean_rel_path(rel_path: str) -> str:
    norm = (rel_path or "src/Main.lean").replace("\\", "/").strip().lstrip("/")
    parts = [p for p in norm.split("/") if p]
    if not parts or any(p in (".", "..") for p in parts):
        raise ValueError(f"Unsafe relative path: {rel_path!r}")
    return "/".join(parts)


def _codepoint_col_to_utf16(line_text: str, col_1based: int) -> int:
    """Convert a 1-based Unicode character column into a 0-based LSP UTF-16 code-unit offset."""
    idx = max(0, min(int(col_1based) - 1, len(line_text)))
    return sum(2 if ord(ch) > 0xFFFF else 1 for ch in line_text[:idx])


def _utf16_col_to_codepoint(line_text: str, utf16_col_0based: int) -> int:
    """Convert a 0-based LSP UTF-16 code-unit offset into a 1-based Unicode character column."""
    target = max(0, int(utf16_col_0based))
    units = 0
    for i, ch in enumerate(line_text):
        if units >= target:
            return i + 1
        units += 2 if ord(ch) > 0xFFFF else 1
    return len(line_text) + 1


def _normalize_replacement(replacement: str) -> str:
    """Normalize line endings and strip trailing newlines from a line-range replacement."""
    return str(replacement).replace("\r\n", "\n").replace("\r", "\n").rstrip("\n")


def _replace_lines(text: str, start_line: int, end_line: int, replacement: str) -> str:
    """Replace 1-based inclusive lines ``[start_line, end_line]`` in ``text`` with ``replacement``."""
    eol = "\r\n" if "\r\n" in text else "\n"
    lines = [ln.rstrip("\r") for ln in text.split("\n")]
    s = int(start_line)
    e = int(end_line)
    if s < 1 or e < s:
        raise ValueError(f"Invalid line range [{s}, {e}]: require 1 <= start_line <= end_line.")
    if s > len(lines) + 1:
        raise ValueError(f"start_line {s} exceeds document length ({len(lines)} lines).")
    norm = _normalize_replacement(replacement)
    head = lines[: s - 1]
    tail = lines[e:]
    return eol.join(head + norm.split("\n") + tail)


def _format_diagnostics(
    raw_diags: list[dict[str, Any]],
    *,
    doc_text: str = "",
    focus_range: Optional[tuple[int, int]] = None,
) -> tuple[list[dict[str, Any]], int, int, int]:
    """Normalize raw LSP diagnostics into 1-based line/col entries plus whole-document counts.

    When ``focus_range=(start_line, end_line)`` is given, include every diagnostic whose range
    overlaps ``[start_line, end_line]`` OR any error / ``sorry`` diagnostic anywhere in the file
    (such as theorem-level ``declaration uses 'sorry'`` warnings or ``by``-anchored errors), so
    ``ok=False`` / ``error_count>0`` / ``sorry_count>0`` never hides the responsible diagnostics.
    """
    lines = doc_text.split("\n") if doc_text else []
    formatted: list[dict[str, Any]] = []
    error_count = 0
    warning_count = 0
    sorry_count = 0
    fs, fe = (int(focus_range[0]), int(focus_range[1])) if focus_range is not None else (1, 0)
    for d in raw_diags:
        if d.get("isSilent"):
            continue
        sev = int(d.get("severity") or 1)
        msg = str(d.get("message") or "").strip()
        rng = d.get("range") or {}
        start = rng.get("start") or {}
        end = rng.get("end") or {}
        s_line0 = int(start.get("line", 0))
        e_line0 = int(end.get("line", 0))
        s_char = int(start.get("character", 0))
        e_char = int(end.get("character", 0))
        s_col = _utf16_col_to_codepoint(lines[s_line0], s_char) if 0 <= s_line0 < len(lines) else s_char + 1
        e_col = _utf16_col_to_codepoint(lines[e_line0], e_char) if 0 <= e_line0 < len(lines) else e_char + 1
        s_line = s_line0 + 1
        e_line = max(s_line, e_line0 + 1)
        is_error = sev == 1
        is_sorry = bool(_SORRY_DIAG_RE.search(msg))
        if is_error:
            error_count += 1
        elif sev == 2:
            warning_count += 1
        if is_sorry:
            sorry_count += 1
        include = True
        if focus_range is not None:
            overlaps = e_line >= fs and s_line <= fe
            include = overlaps or is_error or is_sorry
        if include:
            formatted.append(
                {
                    "severity": sev,
                    "severity_name": _SEVERITY_NAMES.get(sev, "info"),
                    "line": s_line,
                    "col": s_col,
                    "end_line": e_line,
                    "end_col": e_col,
                    "message": msg,
                }
            )
    if focus_range is not None:
        formatted.sort(
            key=lambda item: (
                0 if (item["severity"] == 1 or _SORRY_DIAG_RE.search(item["message"])) else 1,
                0 if (item["end_line"] >= fs and item["line"] <= fe) else 1,
                item["line"],
                item["col"],
            )
        )
    return formatted, error_count, warning_count, sorry_count


def _extract_code_action_edits(
    edit_obj: Any,
    doc_text: str,
    *,
    target_uri: Optional[str] = None,
) -> list[dict[str, Any]]:
    """Flatten LSP WorkspaceEdit (`documentChanges` or `changes`) into deduplicated 1-based edits."""
    if not isinstance(edit_obj, dict):
        return []
    raw_edits: list[dict[str, Any]] = []
    doc_changes = edit_obj.get("documentChanges")
    if isinstance(doc_changes, list):
        for dc in doc_changes:
            if not isinstance(dc, dict) or not isinstance(dc.get("edits"), list):
                continue
            td = dc.get("textDocument")
            dc_uri = td.get("uri") if isinstance(td, dict) else None
            if target_uri is not None and dc_uri is not None and str(dc_uri) != target_uri:
                continue
            raw_edits.extend(e for e in dc["edits"] if isinstance(e, dict))
    changes = edit_obj.get("changes")
    if isinstance(changes, dict):
        for edit_uri, edits in changes.items():
            if target_uri is not None and str(edit_uri) != target_uri:
                continue
            if isinstance(edits, list):
                raw_edits.extend(e for e in edits if isinstance(e, dict))

    lines = doc_text.split("\n") if doc_text else []
    out: list[dict[str, Any]] = []
    seen: set[tuple[int, int, int, int, str]] = set()
    for e in raw_edits:
        rng = e.get("range") or {}
        s = rng.get("start") or {}
        t = rng.get("end") or {}
        sl0 = int(s.get("line", 0))
        tl0 = int(t.get("line", 0))
        sc0 = int(s.get("character", 0))
        tc0 = int(t.get("character", 0))
        item = {
            "start_line": sl0 + 1,
            "start_col": _utf16_col_to_codepoint(lines[sl0], sc0) if 0 <= sl0 < len(lines) else sc0 + 1,
            "end_line": tl0 + 1,
            "end_col": _utf16_col_to_codepoint(lines[tl0], tc0) if 0 <= tl0 < len(lines) else tc0 + 1,
            "new_text": str(e.get("newText") or ""),
        }
        key = (item["start_line"], item["start_col"], item["end_line"], item["end_col"], item["new_text"])
        if key not in seen:
            seen.add(key)
            out.append(item)
    return out


@dataclass
class _DocState:
    version: int = 0
    is_open: bool = False
    text: str = ""
    diagnostics: list[dict[str, Any]] = field(default_factory=list)
    done_event: threading.Event = field(default_factory=threading.Event)
    completed_version: int = 0
    sync_lock: threading.Lock = field(default_factory=threading.Lock)


class LeanLspSession:
    """One persistent ``lake serve`` process bound to a workspace."""

    def __init__(self, workspace_path: str, runner: LeanRunner, *, max_open_docs: Optional[int] = None):
        self.workspace_path = workspace_path.rstrip("/")
        self.runner = runner
        self.last_used = time.monotonic()
        self._write_lock = threading.Lock()
        self._state_lock = threading.Lock()
        self._next_id = 1
        self._pending: dict[int, concurrent.futures.Future[dict[str, Any]]] = {}
        self._docs: dict[str, _DocState] = {}
        self._open_order: list[str] = []
        cfg_max = getattr(getattr(runner, "config", None), "max_open_docs", _DEFAULT_MAX_OPEN_DOCS)
        self._max_open_docs = max(1, int(max_open_docs if max_open_docs is not None else cfg_max))
        self._closed = False
        self._stderr_tail: list[str] = []

        self._proc = self._spawn_server()
        self._reader = threading.Thread(target=self._read_loop, name="lean-lsp-reader", daemon=True)
        self._err_reader = threading.Thread(target=self._stderr_loop, name="lean-lsp-stderr", daemon=True)
        self._reader.start()
        self._err_reader.start()
        self._initialize()

    # ``lake serve`` (and every ``lean --server`` / ``lake setup-file`` it starts for a document) runs inside the same
    # read-only OS sandbox as builds (``runner._SANDBOX_SHELL_LIB``): only a fresh scratch ``$TMPDIR`` and ``/dev/null``
    # are writable, so ``#eval`` in a checked document cannot write the workspace, its packages, the toolchain or
    # ``$HOME``, and cannot reach the network. On Linux (bwrap with its seccomp filter, or Landlock) ``socket(2)`` is
    # denied too, so no host socket is reachable; macOS ``sandbox-exec`` is best effort (``mach-lookup`` stays
    # reachable; see ``runner.py``). Imports must already be built (``lake build`` runs only through the confined
    # build path). No backend => fail closed unless PROOF_FINDER_ALLOW_UNSANDBOXED_BUILD=1.
    # The confined command line is built first (``pf_sandbox_argv``) and started as a plain background job, so
    # ``pf_child`` IS the sandbox launcher (bwrap -- exec'd with its seccomp filter on fd 8, same PID -- or the Landlock
    # subreaper supervisor) -- no intermediate subshell. The wrapper shell stays the process-group leader: on
    # TERM/HUP/INT it forwards TERM straight to that launcher, which takes every server process down with it (bwrap:
    # PID namespace; Landlock: the supervisor, in its own session and process group, SIGKILLs the server's process group -- which no
    # descendant can leave -- and reaps it; it also gets TERM through PDEATHSIG if the wrapper dies), and removes the
    # scratch directory; ``close`` additionally signals the wrapper's whole group. macOS does not reap descendants.
    # The wrapper's only EXIT trap is ``pf_cleanup`` (set explicitly here; the TERM/HUP/INT trap only forwards and the
    # wrapper then exits normally), so the scratch directory AND the bwrap seccomp temp file (``$PF_SECCOMP_BPF``)
    # are removed whenever the wrapper exits normally or on a trapped signal (not if it is SIGKILLed). A planted ``$ws/.lake`` symlink is refused (exit 125) before
    # ``.lake/.pf-build.lock`` is opened through it. Best-effort backends (macOS ``sandbox-exec``, bwrap without its
    # seccomp filter) are used only on operator opt-in (``PROOF_FINDER_ALLOW_BEST_EFFORT_SANDBOX=1``, also implied by
    # ``PROOF_FINDER_ALLOW_UNSANDBOXED_BUILD=1``).
    _SERVE_SCRIPT = (
        "pf_lean_env || exit $?\n"
        "pf_check_lake_dir pf-serve || exit $?\n"
        "if command -v flock >/dev/null 2>&1; then\n"
        "  ( flock -w 300 9 || exit 75; pf_ensure_manifest && pf_ensure_lake_config ) 9>\"$ws/.lake/.pf-build.lock\" || exit $?\n"
        "else\n"
        "  pf_ensure_manifest || exit $?\n"
        "  pf_ensure_lake_config || exit $?\n"
        "fi\n"
        'PF_RW=("$PF_SCRATCH" /dev/null)\n'
        "PF_RO_FILES=()\n"
        "pf_sandbox_argv lake serve -- -Dserver.reportDelayMs=0 || exit $?\n"
        'pf_child=""\n'
        "trap pf_cleanup EXIT\n"
        'trap \'[ -n "$pf_child" ] && kill -TERM "$pf_child" 2>/dev/null\' TERM HUP INT\n'
        'TMPDIR="$PF_SCRATCH" "${PF_ARGV[@]}" <&0 &\n'
        "pf_child=$!\n"
        "rc=0\n"
        'while :; do wait "$pf_child"; rc=$?; kill -0 "$pf_child" 2>/dev/null || break; done\n'
        'exit "$rc"\n'
    )

    def _spawn_server(self) -> Any:
        script = sandbox_shell_prelude() + self._SERVE_SCRIPT
        self._own_group = False
        spawn = self.runner.spawn_bash
        try:
            params = inspect.signature(spawn).parameters
        except (TypeError, ValueError):
            params = {}
        supports_group = "new_session" in params or any(
            p.kind is inspect.Parameter.VAR_KEYWORD for p in params.values()
        )
        if not supports_group:
            # Runner doubles without process-group support.
            return spawn(script, cwd=self.workspace_path)
        proc = spawn(script, cwd=self.workspace_path, new_session=True)
        # The wrapper leads its own process group on POSIX hosts (``spawn_bash(new_session=True)``).
        self._own_group = hasattr(os, "killpg") and os.name == "posix"
        return proc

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
                "initializationOptions": {"hasWidgets": False},
                "capabilities": {
                    "lean": {
                        "incrementalDiagnosticSupport": True,
                        "silentDiagnosticSupport": False,
                    }
                },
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
                incoming = list(params.get("diagnostics") or [])
                is_incremental = bool(params.get("isIncremental"))
                with self._state_lock:
                    doc = self._docs.get(uri)
                    if doc is not None and doc.is_open and (ver is None or int(ver) == doc.version):
                        if is_incremental:
                            doc.diagnostics.extend(incoming)
                        else:
                            doc.diagnostics = incoming

    def _uri_for(self, rel_path: str) -> str:
        clean = _clean_rel_path(rel_path)
        return f"file://{self.workspace_path}/{clean}"

    def _get_open_order_unlocked(self) -> list[str]:
        order = getattr(self, "_open_order", None)
        if order is None:
            order = []
            self._open_order = order
        return order

    def _max_open_limit(self) -> int:
        raw = getattr(self, "_max_open_docs", None)
        if raw is not None:
            return max(1, int(raw))
        cfg = getattr(getattr(self, "runner", None), "config", None)
        return max(1, int(getattr(cfg, "max_open_docs", _DEFAULT_MAX_OPEN_DOCS)))

    def _touch_open_order_unlocked(self, uri: str) -> None:
        order = self._get_open_order_unlocked()
        if uri in order:
            order.remove(uri)
        order.append(uri)

    def _close_doc_under_sync_lock(self, uri: str, doc: _DocState) -> bool:
        """Close one open document while holding ``doc.sync_lock`` (never hold ``_state_lock`` on entry)."""
        with self._state_lock:
            was_open = doc.is_open
            order = self._get_open_order_unlocked()
            if uri in order:
                order.remove(uri)
            if not was_open:
                return False
            # Keep doc.version strictly monotonic across close/reopen cycles.
            doc.is_open = False
            doc.completed_version = 0
            doc.text = ""
            doc.diagnostics = []
        if self.alive:
            try:
                self._send(
                    {
                        "jsonrpc": "2.0",
                        "method": "textDocument/didClose",
                        "params": {"textDocument": {"uri": uri}},
                    }
                )
            except Exception:
                logger.debug("textDocument/didClose failed for %s", uri, exc_info=True)
        return True

    def _evict_lru_documents(self, *, exclude_uri: str) -> int:
        """Evict least-recently-used idle documents above ``max_open_docs`` via ``textDocument/didClose``."""
        limit = self._max_open_limit()
        evicted = 0
        while True:
            with self._state_lock:
                order = self._get_open_order_unlocked()
                if len(order) <= limit:
                    break
                candidates = [(u, self._docs[u]) for u in order if u != exclude_uri and u in self._docs]
            closed_any = False
            for cand_uri, cand_doc in candidates:
                if not cand_doc.sync_lock.acquire(blocking=False):
                    continue
                try:
                    with self._state_lock:
                        still_over = len(self._get_open_order_unlocked()) > limit
                    if not still_over:
                        return evicted
                    if self._close_doc_under_sync_lock(cand_uri, cand_doc):
                        evicted += 1
                        closed_any = True
                        break
                finally:
                    cand_doc.sync_lock.release()
            if not closed_any:
                break
        return evicted

    def close_document(self, rel_path: str) -> bool:
        """Close one document in the LSP server to release its file worker memory."""
        uri = self._uri_for(rel_path)
        with self._state_lock:
            doc = self._docs.get(uri)
        if doc is None:
            return False
        with doc.sync_lock:
            return self._close_doc_under_sync_lock(uri, doc)

    def close_all_documents(self) -> int:
        """Close all open documents in this session (e.g. before ``lake build``) while keeping the server warm."""
        with self._state_lock:
            snapshot = [(u, d) for u, d in self._docs.items() if d.is_open]
        closed = 0
        for uri, doc in snapshot:
            with doc.sync_lock:
                if self._close_doc_under_sync_lock(uri, doc):
                    closed += 1
        return closed

    def open_documents(self) -> list[str]:
        """Return currently open document URIs in least-to-most-recently-used order."""
        with self._state_lock:
            return list(self._get_open_order_unlocked())

    def _get_or_create_doc(self, uri: str) -> _DocState:
        with self._state_lock:
            doc = self._docs.get(uri)
            if doc is None:
                doc = _DocState()
                self._docs[uri] = doc
            return doc

    def _sync_document_locked(
        self,
        uri: str,
        doc: _DocState,
        rel_path: str,
        text: str,
        timeout: float = 90.0,
    ) -> tuple[str, list[dict[str, Any]], int]:
        """Open or update ``doc`` while ``doc.sync_lock`` is already held."""
        t0 = time.monotonic()
        self.last_used = t0
        cached = False
        cached_diags: list[dict[str, Any]] = []
        is_new = False
        prev_text = ""
        version = 0
        with self._state_lock:
            if doc.is_open and doc.text == text and doc.completed_version == doc.version:
                self._touch_open_order_unlocked(uri)
                cached = True
                cached_diags = list(doc.diagnostics)
                need_evict = len(self._get_open_order_unlocked()) > self._max_open_limit()
            else:
                is_new = not doc.is_open
                prev_text = doc.text
                version = doc.version + 1
                doc.version = version
                doc.is_open = True
                doc.text = text
                doc.diagnostics = []
                self._touch_open_order_unlocked(uri)
                need_evict = len(self._get_open_order_unlocked()) > self._max_open_limit()

        if need_evict:
            self._evict_lru_documents(exclude_uri=uri)

        if cached:
            elapsed_ms = int((time.monotonic() - t0) * 1000)
            return uri, cached_diags, elapsed_ms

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
            # Keep doc.version strictly monotonic even on send failure; only roll back open/text/completed state.
            with self._state_lock:
                doc.completed_version = 0
                if is_new:
                    doc.is_open = False
                    doc.text = ""
                    order = self._get_open_order_unlocked()
                    if uri in order:
                        order.remove(uri)
                else:
                    doc.text = prev_text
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

    def sync_document(self, rel_path: str, text: str, timeout: float = 90.0) -> tuple[str, list[dict[str, Any]], int]:
        """Open or update a document and block via ``textDocument/waitForDiagnostics`` until version finishes."""
        uri = self._uri_for(rel_path)
        doc = self._get_or_create_doc(uri)

        # Serialize open/change/wait per document URI so concurrent calls on the same file
        # never send didChange before didOpen or cross-contaminate diagnostics/cache state,
        # while checks on distinct files remain parallel.
        with doc.sync_lock:
            return self._sync_document_locked(uri, doc, rel_path, text, timeout=timeout)

    @staticmethod
    def _has_stale_imports_banner(raw_diags: list[dict[str, Any]]) -> bool:
        return any(_STALE_IMPORTS_BANNER in str(d.get("message") or "") for d in raw_diags)

    def check_code(
        self,
        rel_path: str,
        text: str,
        timeout: float = 90.0,
        *,
        close: bool = False,
        auto_restart_stale: bool = True,
    ) -> dict[str, Any]:
        uri = self._uri_for(rel_path)
        doc = self._get_or_create_doc(uri)
        timeout = max(float(timeout), 1.0)
        deadline = time.monotonic() + timeout
        with doc.sync_lock:
            try:
                uri, raw_diags, elapsed_ms = self._sync_document_locked(uri, doc, rel_path, text, timeout=timeout)
                if auto_restart_stale and self._has_stale_imports_banner(raw_diags):
                    self._close_doc_under_sync_lock(uri, doc)
                    rem = max(min(timeout, 5.0), deadline - time.monotonic())
                    uri, raw_diags, retry_ms = self._sync_document_locked(uri, doc, rel_path, text, timeout=rem)
                    elapsed_ms += retry_ms
            finally:
                if close:
                    self._close_doc_under_sync_lock(uri, doc)

        formatted, error_count, warning_count, sorry_count = _format_diagnostics(raw_diags, doc_text=text)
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

    def _ensure_document_text_locked(
        self,
        uri: str,
        doc: _DocState,
        rel_path: str,
        *,
        text: Optional[str] = None,
        timeout: float = 60.0,
    ) -> tuple[str, str, list[dict[str, Any]]]:
        """Ensure ``doc`` is open and fully elaborated in the LSP while ``doc.sync_lock`` is held."""
        if text is not None:
            uri, diags, _ = self._sync_document_locked(uri, doc, rel_path, text, timeout=timeout)
            return uri, text, diags
        cached_text: Optional[str] = None
        cached_diags: list[dict[str, Any]] = []
        need_evict = False
        with self._state_lock:
            if doc.is_open and doc.version > 0 and doc.completed_version == doc.version:
                self._touch_open_order_unlocked(uri)
                cached_text = doc.text
                cached_diags = list(doc.diagnostics)
                need_evict = len(self._get_open_order_unlocked()) > self._max_open_limit()
        if cached_text is not None:
            if need_evict:
                self._evict_lru_documents(exclude_uri=uri)
            return uri, cached_text, cached_diags
        disk_text = self.runner.read_text(f"{self.workspace_path}/{_clean_rel_path(rel_path)}")
        uri, diags, _ = self._sync_document_locked(uri, doc, rel_path, disk_text, timeout=timeout)
        return uri, disk_text, diags

    def _lsp_position(self, doc_text: str, line_1based: int, col_1based: int) -> dict[str, int]:
        lines = doc_text.split("\n")
        l0 = max(0, int(line_1based) - 1)
        line_str = lines[l0].rstrip("\r") if l0 < len(lines) else ""
        return {"line": l0, "character": _codepoint_col_to_utf16(line_str, col_1based)}

    def _query_code_actions(
        self,
        uri: str,
        doc_text: str,
        raw_diags: list[dict[str, Any]],
        pos: dict[str, int],
        *,
        timeout: float = 30.0,
    ) -> list[dict[str, Any]]:
        line0 = pos["line"]
        overlapping = [
            d
            for d in raw_diags
            if int(((d.get("range") or {}).get("start") or {}).get("line", -1)) <= line0
            <= int(((d.get("range") or {}).get("end") or {}).get("line", -1))
        ]
        params = {
            "textDocument": {"uri": uri},
            "range": {"start": pos, "end": pos},
            "context": {"diagnostics": overlapping},
        }
        resp = self._request("textDocument/codeAction", params, timeout=timeout)
        raw_actions = resp.get("result")
        if not isinstance(raw_actions, list):
            return []
        actions: list[dict[str, Any]] = []
        for item in raw_actions[:12]:
            if not isinstance(item, dict):
                continue
            resolved = item
            if not item.get("edit") and item.get("data") is not None:
                try:
                    res_resp = self._request("codeAction/resolve", item, timeout=timeout)
                    if isinstance(res_resp.get("result"), dict):
                        resolved = res_resp["result"]
                except Exception:
                    resolved = item
            actions.append(
                {
                    "title": str(resolved.get("title") or "(untitled)"),
                    "kind": str(resolved.get("kind") or ""),
                    "edits": _extract_code_action_edits(resolved.get("edit"), doc_text, target_uri=uri),
                }
            )
        return actions

    def get_goal(
        self,
        rel_path: str,
        line: int,
        character: int,
        *,
        end_line: Optional[int] = None,
        text: Optional[str] = None,
        include_hover: bool = False,
        include_code_actions: bool = False,
        timeout: float = 30.0,
    ) -> dict[str, Any]:
        """Query tactic goal, term goal, optional hover/code actions, or a multi-line goal trace."""
        timeout = max(float(timeout), 1.0)
        s = int(line)
        c = int(character)
        if s < 1:
            raise ValueError("line must be >= 1")
        if c < 1:
            raise ValueError("col must be >= 1")
        e_req: Optional[int] = None
        if end_line is not None:
            e_req = int(end_line)
            if e_req < s:
                raise ValueError("end_line must be >= line")

        clean_path = _clean_rel_path(rel_path)
        self.last_used = time.monotonic()
        uri = self._uri_for(clean_path)
        doc = self._get_or_create_doc(uri)
        with doc.sync_lock:
            uri, doc_text, raw_diags = self._ensure_document_text_locked(
                uri, doc, clean_path, text=text, timeout=max(timeout, 60.0)
            )

            if e_req is not None:
                lines = [ln.rstrip("\r") for ln in doc_text.split("\n")]
                e = min(e_req, max(len(lines), s), s + 59)
                range_deadline = time.monotonic() + timeout
                steps: list[dict[str, Any]] = []
                truncated = False
                for lno in range(s, e + 1):
                    line_str = lines[lno - 1] if lno <= len(lines) else ""
                    if not line_str.strip():
                        continue
                    rem = range_deadline - time.monotonic()
                    if rem <= 0:
                        truncated = True
                        break
                    pos = {"line": lno - 1, "character": _codepoint_col_to_utf16(line_str, len(line_str) + 1)}
                    try:
                        goal_resp = self._request(
                            "$/lean/plainGoal",
                            {"textDocument": {"uri": uri}, "position": pos},
                            timeout=min(timeout, rem),
                        )
                    except (TimeoutError, concurrent.futures.TimeoutError):
                        truncated = True
                        break
                    goal_result = goal_resp.get("result") or {}
                    steps.append(
                        {
                            "line": lno,
                            "text": line_str.strip(),
                            "goals": goal_result.get("goals") or [],
                            "rendered": goal_result.get("rendered") or "",
                        }
                    )
                out_range: dict[str, Any] = {
                    "rel_path": clean_path,
                    "start_line": s,
                    "end_line": e,
                    "steps": steps,
                }
                if truncated:
                    out_range["truncated"] = True
                return out_range

            pos = self._lsp_position(doc_text, s, c)
            params = {"textDocument": {"uri": uri}, "position": pos}
            goal_resp = self._request("$/lean/plainGoal", params, timeout=timeout)
            term_resp = self._request("$/lean/plainTermGoal", params, timeout=timeout)

            goal_result = goal_resp.get("result") or {}
            term_result = term_resp.get("result") or {}
            out: dict[str, Any] = {
                "rel_path": clean_path,
                "line": s,
                "col": c,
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
            if include_code_actions:
                out["code_actions"] = self._query_code_actions(uri, doc_text, raw_diags, pos, timeout=timeout)
            return out

    def try_attempts(
        self,
        rel_path: str,
        start_line: int,
        end_line: int,
        attempts: list[str],
        *,
        text: Optional[str] = None,
        goal_line: Optional[int] = None,
        goal_col: Optional[int] = None,
        timeout: float = 90.0,
        per_attempt_timeout: Optional[float] = None,
    ) -> dict[str, Any]:
        """Try multiple in-memory replacements for 1-based lines ``[start_line, end_line]`` without touching disk.

        Reuses Lean's incremental elaboration snapshots before ``start_line`` across all candidates and
        restores the original document text in the LSP afterwards, holding ``doc.sync_lock`` across the
        whole batch so concurrent same-URI callers never observe a temporary candidate buffer.
        """
        if not isinstance(attempts, list) or not attempts:
            raise ValueError("attempts must be a non-empty list of candidate Lean text replacements.")
        if len(attempts) > 20:
            raise ValueError("At most 20 attempts may be evaluated in a single lean_attempts call.")
        s = int(start_line)
        e = int(end_line)
        if s < 1 or e < s:
            raise ValueError(f"Invalid line range [{s}, {e}]: require 1 <= start_line <= end_line.")
        if goal_line is not None and int(goal_line) < 1:
            raise ValueError("goal_line must be >= 1")
        if goal_col is not None and int(goal_col) < 1:
            raise ValueError("goal_col must be >= 1")

        timeout = max(float(timeout), 1.0)
        per_cap = max(float(per_attempt_timeout), 1.0) if per_attempt_timeout is not None else None
        t_total = time.monotonic()
        batch_deadline = t_total + timeout
        self.last_used = t_total
        uri = self._uri_for(rel_path)
        doc = self._get_or_create_doc(uri)
        results: list[dict[str, Any]] = []
        best_index: Optional[int] = None
        budget_exhausted = False
        restore_failed = False

        with doc.sync_lock:
            uri, original, _ = self._ensure_document_text_locked(uri, doc, rel_path, text=text, timeout=timeout)
            try:
                for idx, raw_alt in enumerate(attempts):
                    rem = batch_deadline - time.monotonic()
                    if rem <= 0:
                        budget_exhausted = True
                        break
                    remaining_attempts = len(attempts) - idx
                    if per_cap is not None:
                        cand_timeout = min(per_cap, rem)
                    elif len(attempts) > 1:
                        # Bound each candidate to a fair share of remaining budget (at least 1s when available)
                        # so one slow tactic cannot starve later candidates in the batch.
                        cand_timeout = min(rem, max(1.0, rem / remaining_attempts))
                    else:
                        cand_timeout = rem
                    alt = _normalize_replacement(raw_alt)
                    alt_lines = alt.split("\n")
                    preview = (alt_lines[0] if alt_lines else "").strip()[:120]
                    e_new = s + len(alt_lines) - 1
                    default_gl = e_new
                    default_gc = len(alt_lines[-1]) + 1
                    gl = int(goal_line) if goal_line is not None else default_gl
                    gc = int(goal_col) if goal_col is not None else default_gc
                    candidate_text = _replace_lines(original, s, e, alt)
                    t_cand = time.monotonic()
                    try:
                        uri, raw_diags, elapsed_ms = self._sync_document_locked(
                            uri, doc, rel_path, candidate_text, timeout=cand_timeout
                        )
                        formatted, error_count, warning_count, sorry_count = _format_diagnostics(
                            raw_diags, doc_text=candidate_text, focus_range=(s, e_new)
                        )
                        pos = self._lsp_position(candidate_text, gl, gc)
                        goal_rem = max(0.5, min(cand_timeout, 30.0, batch_deadline - time.monotonic()))
                        goal_resp = self._request(
                            "$/lean/plainGoal",
                            {"textDocument": {"uri": uri}, "position": pos},
                            timeout=goal_rem,
                        )
                    except (TimeoutError, concurrent.futures.TimeoutError) as exc:
                        results.append(
                            {
                                "index": idx,
                                "preview": preview,
                                "ok": False,
                                "compiles": False,
                                "timed_out": True,
                                "error": _truncate_text(str(exc) or f"Attempt {idx} timed out", _MAX_DIAG_MESSAGE_CHARS),
                                "error_count": 0,
                                "warning_count": 0,
                                "sorry_count": 0,
                                "diagnostics": [],
                                "goal_line": gl,
                                "goals": [],
                                "elapsed_ms": int((time.monotonic() - t_cand) * 1000),
                            }
                        )
                        continue
                    goal_result = goal_resp.get("result") or {}
                    ok = error_count == 0 and sorry_count == 0
                    if ok and best_index is None:
                        best_index = idx
                    bounded_diags: list[dict[str, Any]] = []
                    for d in formatted[:12]:
                        item = dict(d)
                        if isinstance(item.get("message"), str):
                            item["message"] = _truncate_text(item["message"], _MAX_DIAG_MESSAGE_CHARS)
                        bounded_diags.append(item)
                    raw_goals = goal_result.get("goals") or []
                    bounded_goals = [_truncate_text(str(g), _MAX_GOAL_TEXT_CHARS) for g in raw_goals[:8]]
                    rendered_dedup = _dedup_rendered_goal(raw_goals, str(goal_result.get("rendered") or ""))
                    entry: dict[str, Any] = {
                        "index": idx,
                        "preview": preview,
                        "ok": ok,
                        "compiles": error_count == 0,
                        "timed_out": False,
                        "error_count": error_count,
                        "warning_count": warning_count,
                        "sorry_count": sorry_count,
                        "diagnostics": bounded_diags,
                        "goal_line": gl,
                        "goals": bounded_goals,
                        "elapsed_ms": elapsed_ms,
                    }
                    if rendered_dedup:
                        entry["rendered"] = rendered_dedup
                    results.append(entry)
            finally:
                if self.alive:
                    try:
                        self._sync_document_locked(
                            uri, doc, rel_path, original, timeout=min(timeout, 30.0)
                        )
                    except Exception:
                        restore_failed = True
                        with self._state_lock:
                            doc.completed_version = 0
                        logger.warning(
                            "Failed to restore original text in LSP after lean_attempts for %s",
                            rel_path,
                            exc_info=True,
                        )

        out: dict[str, Any] = {
            "rel_path": _clean_rel_path(rel_path),
            "start_line": s,
            "end_line": e,
            "attempt_count": len(results),
            "best_index": best_index,
            "results": results,
            "elapsed_ms": int((time.monotonic() - t_total) * 1000),
        }
        if budget_exhausted:
            out["budget_exhausted"] = True
        if restore_failed:
            out["restore_failed"] = True
        return out

    def _signal_tree(self, sig: int) -> None:
        """Signal the server's whole process group (wrapper, sandbox launcher, ``lake serve``, ``lean --server``)."""
        pid = getattr(self._proc, "pid", None)
        if getattr(self, "_own_group", False) and isinstance(pid, int) and pid > 0:
            # The group outlives its (possibly already reaped) leader while any member, e.g. a ``lean --server``
            # worker, is still running; ``killpg`` reaches those members too.
            try:
                os.killpg(pid, sig)
            except (ProcessLookupError, PermissionError, OSError):
                pass
            return
        if self._proc.poll() is not None:
            return
        try:
            self._proc.send_signal(sig) if hasattr(self._proc, "send_signal") else self._proc.terminate()
        except Exception:
            pass

    @staticmethod
    def _bounded(fn: Any, timeout: float) -> bool:
        """Run ``fn`` in a daemon thread; True if it finished (successfully or not) within ``timeout`` seconds."""
        done = threading.Event()

        def _run() -> None:
            try:
                fn()
            except Exception:
                pass
            finally:
                done.set()

        threading.Thread(target=_run, name="lean-lsp-close", daemon=True).start()
        return done.wait(timeout)

    def close(self) -> None:
        """Shut the server down cleanly: LSP ``shutdown``/``exit``, close stdin, then TERM and finally KILL the group.

        Leaves no ``lake serve`` or ``lean --server`` child behind (they would otherwise keep the workspace's oleans
        mapped and hold the stderr pipe open).
        """
        was_closed = self._closed
        signalled = False
        try:
            if not was_closed and self._proc.poll() is None and self._proc.stdin is not None:
                with self._state_lock:
                    req_id = self._next_id
                    self._next_id += 1
                frames = b""
                for payload in (
                    {"jsonrpc": "2.0", "id": req_id, "method": "shutdown", "params": None},
                    {"jsonrpc": "2.0", "method": "exit", "params": None},
                ):
                    body = json.dumps(payload).encode("utf-8")
                    frames += f"Content-Length: {len(body)}\r\n\r\n".encode("ascii") + body

                def _write_goodbye() -> None:
                    with self._write_lock:
                        self._proc.stdin.write(frames)
                        self._proc.stdin.flush()

                # A wedged server with a full stdin pipe would block this write (and any writer holding
                # ``_write_lock``) forever: bound it, and if it does not finish, signal the group first -- the
                # server's death breaks the pipe and unblocks the writer.
                if not self._bounded(_write_goodbye, 2.0):
                    self._signal_tree(signal.SIGTERM)
                    signalled = True
        finally:
            self._closed = True

        def _close_stdin() -> None:
            if self._proc.stdin is not None:
                self._proc.stdin.close()

        if not self._bounded(_close_stdin, 2.0) and not signalled:
            self._signal_tree(signal.SIGTERM)
            if not self._bounded(_close_stdin, 2.0):
                # The daemon close thread stays blocked until the server's pipe breaks (it is never joined).
                logger.warning("Lean LSP server for %s did not release its stdin pipe; leaving a blocked close thread",
                               getattr(self, "workspace_path", "?"))
        try:
            try:
                self._proc.wait(timeout=3)
            except subprocess.TimeoutExpired:
                pass
            # Always signal the group: the wrapper may have exited while a ``lean --server`` worker lingers.
            self._signal_tree(signal.SIGTERM)
            try:
                self._proc.wait(timeout=3)
            except subprocess.TimeoutExpired:
                pass
            self._signal_tree(signal.SIGKILL)
            try:
                self._proc.wait(timeout=3)
            except subprocess.TimeoutExpired:
                pass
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

    def close_workspace_documents(self, workspace_path: str) -> int:
        """Close all open documents on the active LSP session for ``workspace_path`` without killing the server."""
        key = workspace_path.rstrip("/")
        with self._lock:
            sess = self._sessions.get(key)
        if sess is not None and sess.alive:
            return sess.close_all_documents()
        return 0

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
