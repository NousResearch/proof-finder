/**
 * Proof Finder Desktop plugin — live /proofs workspace, interactive proof DAG,
 * failed-approach ledger, comparator verdict view, status-bar chip, and
 * ::proof-status inline chat card.
 *
 * Plain uncompiled ESM. Imports only @hermes/plugin-sdk, react, react/jsx-runtime.
 * All colors use Hermes theme tokens (no hardcoded hex/rgb).
 */

import {
  Badge,
  Button,
  cn,
  Codicon,
  CopyButton,
  Dialog,
  DialogContent,
  DialogDescription,
  DialogFooter,
  DialogHeader,
  DialogTitle,
  DropdownMenu,
  DropdownMenuContent,
  DropdownMenuTrigger,
  EmptyState,
  ErrorState,
  formatAgo,
  GlyphSpinner,
  haptic,
  host,
  Input,
  ModelCatalogMenu,
  ModelMenuCloseContext,
  PALETTE_AREA,
  queryClient,
  reasoningEffortLabel,
  ROUTES_AREA,
  SIDEBAR_NAV_AREA,
  STATUSBAR_AREAS,
  StatusDot,
  Tabs,
  TabsList,
  TabsTrigger,
  Textarea,
  Tip,
  TRANSCRIPT_DIRECTIVE_AREA,
  useMutation,
  usePluginI18n,
  useQuery,
  useQueryClient
} from '@hermes/plugin-sdk'
import { useEffect, useMemo, useRef, useState } from 'react'
import { jsx, jsxs } from 'react/jsx-runtime'

const ID = 'proof-finder'
const ROUTE = '/proofs'
const POLL_MS = 4000
const READ_TIMEOUT_MS = 15_000

const ACTIVE_PAPER_STATUSES = new Set(['authoring', 'refereeing', 'revising'])

function isStatusActive(data) {
  if (!data) return false
  if (typeof data.active_work === 'boolean') return data.active_work
  return Boolean(
    (data.running_verifications || 0) > 0 ||
    (data.running_campaigns || 0) > 0 ||
    (data.running_paper_runs || 0) > 0 ||
    data.setup_running ||
    data.environment?.setup?.running
  )
}

function isProjectActive(proj) {
  if (!proj) return false
  return Boolean(
    proj.campaign?.status === 'running' ||
    proj.latest_verification?.status === 'running' ||
    ACTIVE_PAPER_STATUSES.has(proj.paper_run?.status)
  )
}

const DEFAULT_CHALLENGE = `import Mathlib

theorem inf_primes_example : ∀ n : ℕ, ∃ p : ℕ, n ≤ p ∧ Nat.Prime p := by
  sorry
`

const STATUS_BADGE = {
  open: { variant: 'muted', label: 'Open', tone: 'muted' },
  working: { variant: 'warn', label: 'Working', tone: 'warn' },
  proved: { variant: 'success', label: 'Proved', tone: 'good' },
  verified: { variant: 'success', label: 'Verified', tone: 'good' },
  disproved: { variant: 'destructive', label: 'Disproved', tone: 'bad' },
  blocked: { variant: 'destructive', label: 'Blocked', tone: 'bad' },
  running: { variant: 'warn', label: 'Running', tone: 'warn' },
  done: { variant: 'success', label: 'Done', tone: 'good' },
  accepted: { variant: 'success', label: 'Accepted', tone: 'good' },
  rejected: { variant: 'destructive', label: 'Rejected', tone: 'bad' },
  error: { variant: 'destructive', label: 'Error', tone: 'bad' },
  failed: { variant: 'destructive', label: 'Failed', tone: 'bad' },
  stalled: { variant: 'warn', label: 'Stalled', tone: 'warn' },
  partial: { variant: 'warn', label: 'Partial', tone: 'warn' }
}

function toneColorVar(tone) {
  if (tone === 'good') return 'var(--ui-green)'
  if (tone === 'warn') return 'var(--ui-yellow)'
  if (tone === 'bad') return 'var(--ui-red)'
  return 'var(--ui-text-quaternary)'
}

function ColorDot({ tone = 'muted', size = 8 }) {
  return jsx('span', {
    'aria-hidden': true,
    style: {
      display: 'inline-block',
      width: `${size}px`,
      height: `${size}px`,
      borderRadius: '9999px',
      flexShrink: 0,
      backgroundColor: toneColorVar(tone)
    }
  })
}

function statusMeta(status) {
  return STATUS_BADGE[status] || { variant: 'muted', label: String(status || 'Unknown'), tone: 'muted' }
}

function formatDurationMs(ms) {
  if (!ms || ms < 0) return '—'
  if (ms < 1000) return `${Math.round(ms)}ms`
  if (ms < 60_000) return `${(ms / 1000).toFixed(1)}s`
  const mins = Math.floor(ms / 60_000)
  const secs = Math.round((ms % 60_000) / 1000)
  return `${mins}m ${secs}s`
}

function formatEpochAgo(sec) {
  if (!sec) return '—'
  try {
    return formatAgo(sec * 1000)
  } catch {
    return new Date(sec * 1000).toLocaleTimeString()
  }
}

/**
 * Shortest angular difference in [-PI, PI] from a to b.
 */
function angleDelta(a, b) {
  let d = b - a
  while (d > Math.PI) d -= Math.PI * 2
  while (d < -Math.PI) d += Math.PI * 2
  return d
}

/**
 * Compute deterministic Sugiyama-ordered layered positions for a proof DAG
 * (roots at layer 0, child dependencies below), using barycenter ordering to
 * cut edge crossings and adaptive column wrapping for wide layers. Pure function.
 */
export function layoutProofDag(lemmas, deps, containerWidth) {
  const width = Math.max(420, Number(containerWidth) || 680)
  const nodeW = 196
  const nodeH = 66
  const gapX = 22
  const gapY = 48
  const subGapY = 18
  const padX = 24
  const padY = 24
  const maxCols = lemmas && lemmas.length > 80 ? 10 : lemmas && lemmas.length > 36 ? 8 : 6

  if (!Array.isArray(lemmas) || lemmas.length === 0) {
    return { mode: 'layered', compact: false, nodes: [], edges: [], rings: [], width, height: 180, cx: width / 2, cy: 90 }
  }

  const byId = new Map(lemmas.map(l => [l.id, l]))
  const childrenOf = new Map()
  const parentsOf = new Map()
  for (const l of lemmas) {
    childrenOf.set(l.id, [])
    parentsOf.set(l.id, [])
  }
  for (const e of deps || []) {
    if (byId.has(e.parent) && byId.has(e.child)) {
      childrenOf.get(e.parent).push(e.child)
      parentsOf.get(e.child).push(e.parent)
    }
  }

  const layerOf = new Map()
  const roots = lemmas.filter(l => l.is_root || parentsOf.get(l.id).length === 0)
  const queue = []
  for (const r of roots) {
    layerOf.set(r.id, 0)
    queue.push(r.id)
  }
  let guard = 0
  while (queue.length > 0 && guard < lemmas.length * lemmas.length + 10) {
    guard += 1
    const cur = queue.shift()
    const nextLayer = (layerOf.get(cur) || 0) + 1
    for (const child of childrenOf.get(cur) || []) {
      if ((layerOf.get(child) ?? -1) < nextLayer) {
        layerOf.set(child, nextLayer)
        queue.push(child)
      }
    }
  }
  for (const l of lemmas) {
    if (!layerOf.has(l.id)) layerOf.set(l.id, 0)
  }

  const layers = new Map()
  for (const l of lemmas) {
    const lv = layerOf.get(l.id)
    if (!layers.has(lv)) layers.set(lv, [])
    layers.get(lv).push(l)
  }
  const sortedLevels = [...layers.keys()].sort((a, b) => a - b)

  // 2-pass barycenter crossing reduction across layers.
  const orderIndex = new Map()
  for (const lv of sortedLevels) {
    layers.get(lv).forEach((l, i) => orderIndex.set(l.id, i))
  }
  for (let pass = 0; pass < 2; pass += 1) {
    for (let li = 1; li < sortedLevels.length; li += 1) {
      const row = layers.get(sortedLevels[li])
      row.sort((a, b) => {
        const pa = parentsOf.get(a.id) || []
        const pb = parentsOf.get(b.id) || []
        const ba = pa.length ? pa.reduce((s, id) => s + (orderIndex.get(id) ?? 0), 0) / pa.length : orderIndex.get(a.id) ?? 0
        const bb = pb.length ? pb.reduce((s, id) => s + (orderIndex.get(id) ?? 0), 0) / pb.length : orderIndex.get(b.id) ?? 0
        if (Math.abs(ba - bb) > 1e-6) return ba - bb
        return (orderIndex.get(a.id) ?? 0) - (orderIndex.get(b.id) ?? 0)
      })
      row.forEach((l, i) => orderIndex.set(l.id, i))
    }
    for (let li = sortedLevels.length - 2; li >= 0; li -= 1) {
      const row = layers.get(sortedLevels[li])
      row.sort((a, b) => {
        const ca = childrenOf.get(a.id) || []
        const cb = childrenOf.get(b.id) || []
        const ba = ca.length ? ca.reduce((s, id) => s + (orderIndex.get(id) ?? 0), 0) / ca.length : orderIndex.get(a.id) ?? 0
        const bb = cb.length ? cb.reduce((s, id) => s + (orderIndex.get(id) ?? 0), 0) / cb.length : orderIndex.get(b.id) ?? 0
        if (Math.abs(ba - bb) > 1e-6) return ba - bb
        return (orderIndex.get(a.id) ?? 0) - (orderIndex.get(b.id) ?? 0)
      })
      row.forEach((l, i) => orderIndex.set(l.id, i))
    }
  }

  // Wrap any wide layer (>maxCols) into tidy horizontal sub-rows.
  const levelChunks = new Map()
  let maxRowW = width
  for (const lv of sortedLevels) {
    const row = layers.get(lv)
    const chunks = []
    for (let i = 0; i < row.length; i += maxCols) {
      chunks.push(row.slice(i, i + maxCols))
    }
    levelChunks.set(lv, chunks)
    for (const ch of chunks) {
      const rowW = padX * 2 + ch.length * nodeW + Math.max(0, ch.length - 1) * gapX
      if (rowW > maxRowW) maxRowW = rowW
    }
  }

  const posById = new Map()
  const nodes = []
  let curY = padY
  for (const lv of sortedLevels) {
    const chunks = levelChunks.get(lv)
    chunks.forEach((chunk, subIdx) => {
      const totalRowW = chunk.length * nodeW + Math.max(0, chunk.length - 1) * gapX
      const startX = Math.max(padX, (maxRowW - totalRowW) / 2)
      const y = curY + subIdx * (nodeH + subGapY)
      chunk.forEach((lemma, idx) => {
        const x = startX + idx * (nodeW + gapX)
        const node = {
          lemma,
          x,
          y,
          w: nodeW,
          h: nodeH,
          cx: x + nodeW / 2,
          cy: y + nodeH / 2,
          r: 8,
          angle: 0,
          radius: 0,
          layer: lv,
          inDeg: (parentsOf.get(lemma.id) || []).length,
          outDeg: (childrenOf.get(lemma.id) || []).length
        }
        posById.set(lemma.id, node)
        nodes.push(node)
      })
    })
    curY += chunks.length * nodeH + Math.max(0, chunks.length - 1) * subGapY + gapY
  }

  const edges = []
  for (const e of deps || []) {
    const p = posById.get(e.parent)
    const c = posById.get(e.child)
    if (!p || !c) continue
    const x1 = p.x + p.w / 2
    const y1 = p.y + p.h
    const x2 = c.x + c.w / 2
    const y2 = c.y
    const midY = (y1 + y2) / 2
    edges.push({
      key: `${e.parent}->${e.child}`,
      parent: e.parent,
      child: e.child,
      x1,
      y1,
      x2,
      y2,
      d: `M ${x1} ${y1} C ${x1} ${midY}, ${x2} ${midY}, ${x2} ${y2}`,
      childStatus: c.lemma.status
    })
  }

  const height = Math.max(200, curY - gapY + padY)
  return { mode: 'layered', compact: false, nodes, edges, rings: [], width: maxRowW, height, cx: maxRowW / 2, cy: height / 2 }
}

/**
 * Concentric radial constellation layout centered on the root theorem(s).
 * Uses shortest BFS ring depth, subtree-weighted angular wedges, 2-pass circular
 * barycenter ordering, staggered sub-bands for crowded rings, and bundled radial
 * Bezier arcs so 100-350+ lemma DAGs stay compact, circular, and readable. Pure function.
 */
export function layoutProofDagRadial(lemmas, deps, containerWidth) {
  const minDim = Math.max(540, Number(containerWidth) || 720)
  if (!Array.isArray(lemmas) || lemmas.length === 0) {
    return { mode: 'radial', compact: false, nodes: [], edges: [], rings: [], width: minDim, height: 420, cx: minDim / 2, cy: 210 }
  }

  const byId = new Map(lemmas.map(l => [l.id, l]))
  const childrenOf = new Map()
  const parentsOf = new Map()
  for (const l of lemmas) {
    childrenOf.set(l.id, [])
    parentsOf.set(l.id, [])
  }
  for (const e of deps || []) {
    if (byId.has(e.parent) && byId.has(e.child)) {
      childrenOf.get(e.parent).push(e.child)
      parentsOf.get(e.child).push(e.parent)
    }
  }

  const explicitRoots = lemmas.filter(l => l.is_root)
  const roots = explicitRoots.length > 0 ? explicitRoots : lemmas.filter(l => parentsOf.get(l.id).length === 0)
  const startRoots = roots.length > 0 ? roots : [lemmas[0]]

  // Shortest-path BFS ring depth from root theorem(s) creates tight, legible concentric shells.
  const depthOf = new Map()
  const treeParent = new Map()
  const treeKids = new Map(lemmas.map(l => [l.id, []]))
  const bfsQueue = []
  for (const r of startRoots) {
    if (!depthOf.has(r.id)) {
      depthOf.set(r.id, 0)
      bfsQueue.push(r.id)
    }
  }
  let head = 0
  while (head < bfsQueue.length) {
    const cur = bfsQueue[head++]
    const d = depthOf.get(cur)
    for (const ch of childrenOf.get(cur) || []) {
      if (!depthOf.has(ch)) {
        depthOf.set(ch, d + 1)
        treeParent.set(ch, cur)
        treeKids.get(cur).push(ch)
        bfsQueue.push(ch)
      }
    }
  }
  let maxDepth = 0
  for (const d of depthOf.values()) if (d > maxDepth) maxDepth = d
  const detached = lemmas.filter(l => !depthOf.has(l.id))
  if (detached.length > 0) {
    const outer = maxDepth + 1
    for (const l of detached) depthOf.set(l.id, outer)
    maxDepth = outer
  }

  // Subtree weights on the spanning tree so big proof branches claim proportional angular wedges.
  const weightOf = new Map()
  const computeWeight = id => {
    if (weightOf.has(id)) return weightOf.get(id)
    const kids = treeKids.get(id) || []
    let w = 1
    for (const k of kids) w += computeWeight(k)
    weightOf.set(id, w)
    return w
  }
  for (const r of startRoots) computeWeight(r.id)

  const angleOf = new Map()
  const assignWedge = (id, a0, a1) => {
    const mid = (a0 + a1) / 2
    angleOf.set(id, mid)
    const kids = treeKids.get(id) || []
    if (kids.length === 0) return
    const totalW = kids.reduce((s, k) => s + (weightOf.get(k) || 1), 0) || 1
    let cur = a0
    for (const k of kids) {
      const span = ((a1 - a0) * (weightOf.get(k) || 1)) / totalW
      assignWedge(k, cur, cur + span)
      cur += span
    }
  }
  const totalRootW = startRoots.reduce((s, r) => s + (weightOf.get(r.id) || 1), 0) || 1
  let rootAngle = -Math.PI / 2
  for (const r of startRoots) {
    const span = (Math.PI * 2 * (weightOf.get(r.id) || 1)) / totalRootW
    assignWedge(r.id, rootAngle, rootAngle + span)
    rootAngle += span
  }
  if (detached.length > 0) {
    detached.forEach((l, idx) => {
      angleOf.set(l.id, -Math.PI / 2 + (Math.PI * 2 * idx) / detached.length)
    })
  }

  // Group into concentric rings and refine angular ordering by circular neighbor barycenter,
  // preserving proportional tree-wedge angles (only separating locally crowded neighbors)
  // so every branch radiates straight outward from its parent without spiral shear.
  const ringMap = new Map()
  for (const l of lemmas) {
    const d = depthOf.get(l.id) ?? 0
    if (!ringMap.has(d)) ringMap.set(d, [])
    ringMap.get(d).push(l)
  }
  const sortedRings = [...ringMap.keys()].sort((a, b) => a - b)

  const normAngle = a => {
    let x = (a + Math.PI / 2) % (Math.PI * 2)
    if (x < 0) x += Math.PI * 2
    return x
  }

  for (let pass = 0; pass < 2; pass += 1) {
    for (const d of sortedRings) {
      if (d === 0) continue
      const row = ringMap.get(d)
      const targetAngle = new Map()
      for (const l of row) {
        const nbrs = [...(parentsOf.get(l.id) || []), ...(childrenOf.get(l.id) || [])].filter(id => angleOf.has(id))
        const orig = angleOf.get(l.id) ?? -Math.PI / 2
        if (nbrs.length === 0) {
          targetAngle.set(l.id, orig)
        } else {
          let sx = 0
          let sy = 0
          for (const nid of nbrs) {
            const w = (depthOf.get(nid) ?? d) < d ? 2.4 : 0.6
            const a = angleOf.get(nid)
            sx += w * Math.cos(a)
            sy += w * Math.sin(a)
          }
          const mean = Math.hypot(sx, sy) > 1e-6 ? Math.atan2(sy, sx) : orig
          targetAngle.set(l.id, orig + 0.5 * angleDelta(orig, mean))
        }
      }
      row.sort((a, b) => normAngle(targetAngle.get(a.id) ?? 0) - normAngle(targetAngle.get(b.id) ?? 0))
      for (const l of row) angleOf.set(l.id, targetAngle.get(l.id) ?? angleOf.get(l.id) ?? 0)
    }
  }

  // Adaptive mode: full cards for <=26 visible nodes; constellation hubs+dots for dense proofs.
  const compact = lemmas.length > 26
  const cardW = 148
  const cardH = 44
  const maxPerBand = compact ? 44 : 16
  const subBandStep = compact ? 26 : 58
  const minRingGap = compact ? 76 : 112

  const radiusOf = new Map()
  const rings = []
  let prevOuterR = 0

  for (const d of sortedRings) {
    const row = ringMap.get(d)
    const count = row.length
    if (d === 0 && count === 1) {
      radiusOf.set(row[0].id, 0)
      prevOuterR = compact ? 56 : cardW * 0.58
      continue
    }
    const bands = Math.max(1, Math.ceil(count / maxPerBand))
    const perBand = Math.ceil(count / bands)
    const minArc = compact ? (d === 1 ? 40 : 26) : 162
    const minRFromArc = (perBand * minArc) / (Math.PI * 2)
    const baseR = d === 0
      ? Math.max(compact ? 48 : 108, minRFromArc)
      : Math.max(prevOuterR + minRingGap, minRFromArc)

    const bandCenterR = baseR + ((bands - 1) * subBandStep) / 2
    rings.push({ depth: d, radius: bandCenterR, innerR: baseR, outerR: baseR + (bands - 1) * subBandStep, count })

    // Split into staggered sub-bands and relax each sub-band's angles locally around desired
    // parent-aligned angles so branches radiate cleanly outward with guaranteed arc separation.
    const bandBuckets = Array.from({ length: bands }, () => [])
    row.forEach((l, i) => bandBuckets[i % bands].push(l))
    bandBuckets.forEach((bucket, band) => {
      const m = bucket.length
      if (m === 0) return
      const rBand = baseR + band * subBandStep
      const minGap = Math.min((Math.PI * 2) / m, minArc / Math.max(1, rBand))
      // Unwrap target angles into [0, 2*PI) in sorted order, then relax + exact-clamp to guarantee >= minGap.
      const angs = bucket.map(l => normAngle(angleOf.get(l.id) ?? 0))
      for (let relax = 0; relax < 28; relax += 1) {
        let moved = false
        for (let i = 0; i < m; i += 1) {
          const j = (i + 1) % m
          let gap = angs[j] - angs[i]
          if (j === 0) gap += Math.PI * 2
          if (gap < minGap) {
            const push = (minGap - gap) * 0.55
            angs[i] -= push
            angs[j] += push
            moved = true
          }
        }
        if (!moved) break
      }
      // Hard forward sweep guarantee in case a single dense sector saturated 28 passes.
      for (let i = 1; i < m; i += 1) {
        if (angs[i] < angs[i - 1] + minGap) angs[i] = angs[i - 1] + minGap
      }
      const totalSpan = angs[m - 1] - angs[0]
      const maxSpan = Math.PI * 2 - minGap
      if (totalSpan > maxSpan && m > 1) {
        const start = angs[0]
        for (let i = 0; i < m; i += 1) {
          angs[i] = start + ((angs[i] - start) * maxSpan) / totalSpan
        }
      }
      bucket.forEach((l, i) => {
        angleOf.set(l.id, angs[i] - Math.PI / 2)
        radiusOf.set(l.id, rBand)
      })
    })
    prevOuterR = baseR + (bands - 1) * subBandStep
  }

  const labelPad = compact ? 115 : cardW * 0.65 + 36
  const outerBound = Math.max(220, prevOuterR + labelPad)
  const canvasSize = Math.max(minDim, Math.ceil(outerBound * 2))
  const cx = canvasSize / 2
  const cy = canvasSize / 2

  const posById = new Map()
  const nodes = []
  for (const l of lemmas) {
    const d = depthOf.get(l.id) ?? 0
    const rad = radiusOf.get(l.id) ?? 0
    const ang = angleOf.get(l.id) ?? 0
    const nx = cx + rad * Math.cos(ang)
    const ny = cy + rad * Math.sin(ang)
    const inDeg = (parentsOf.get(l.id) || []).length
    const outDeg = (childrenOf.get(l.id) || []).length
    const deg = inDeg + outDeg
    const dotR = l.is_root || d === 0
      ? 14
      : l.isCluster
        ? 11
        : deg >= 8
          ? 8.5
          : deg >= 4
            ? 6.8
            : 5.2
    const w = compact ? dotR * 2 : cardW
    const h = compact ? dotR * 2 : cardH
    const node = {
      lemma: l,
      x: nx - w / 2,
      y: ny - h / 2,
      w,
      h,
      cx: nx,
      cy: ny,
      r: dotR,
      angle: ang,
      radius: rad,
      layer: d,
      inDeg,
      outDeg
    }
    posById.set(l.id, node)
    nodes.push(node)
  }

  // Hierarchical edge bundling: pull cubic Bezier control points softly along radial spokes.
  const edges = []
  for (const e of deps || []) {
    const p = posById.get(e.parent)
    const c = posById.get(e.child)
    if (!p || !c) continue
    const x1 = p.cx
    const y1 = p.cy
    const x2 = c.cx
    const y2 = c.cy
    let dPath
    if (p.radius < 1) {
      const midR = c.radius * 0.45
      const mx = cx + midR * Math.cos(c.angle)
      const my = cy + midR * Math.sin(c.angle)
      dPath = `M ${x1} ${y1} Q ${mx} ${my}, ${x2} ${y2}`
    } else {
      const da = angleDelta(p.angle, c.angle)
      const rSpan = c.radius - p.radius
      // Bundle long cross-ring chords slightly inward so they never slash straight across hubs.
      const sag = Math.min(48, Math.abs(da) * 18)
      const r1 = Math.max(18, p.radius + rSpan * 0.34 - sag * 0.35)
      const r2 = Math.max(18, p.radius + rSpan * 0.68 - sag * 0.35)
      const a1 = p.angle + da * 0.22
      const a2 = p.angle + da * 0.78
      const c1x = cx + r1 * Math.cos(a1)
      const c1y = cy + r1 * Math.sin(a1)
      const c2x = cx + r2 * Math.cos(a2)
      const c2y = cy + r2 * Math.sin(a2)
      dPath = `M ${x1.toFixed(1)} ${y1.toFixed(1)} C ${c1x.toFixed(1)} ${c1y.toFixed(1)}, ${c2x.toFixed(1)} ${c2y.toFixed(1)}, ${x2.toFixed(1)} ${y2.toFixed(1)}`
    }
    edges.push({
      key: `${e.parent}->${e.child}`,
      parent: e.parent,
      child: e.child,
      x1,
      y1,
      x2,
      y2,
      d: dPath,
      childStatus: c.lemma.status
    })
  }

  return {
    mode: 'radial',
    compact,
    nodes,
    edges,
    rings,
    width: canvasSize,
    height: canvasSize,
    cx,
    cy
  }
}

/**
 * Analyze proved subtrees so big DAGs can collapse/expand proved branches cleanly
 * while keeping the open spine and active leaves always visible.
 */
function analyzeProvedBranches(lemmas, deps) {
  const byId = new Map((lemmas || []).map(l => [l.id, l]))
  const childrenOf = new Map()
  const parentsOf = new Map()
  for (const l of lemmas || []) {
    childrenOf.set(l.id, [])
    parentsOf.set(l.id, [])
  }
  for (const e of deps || []) {
    if (byId.has(e.parent) && byId.has(e.child)) {
      childrenOf.get(e.parent).push(e.child)
      parentsOf.get(e.child).push(e.parent)
    }
  }

  const isClosed = st => st === 'proved' || st === 'verified'
  const pureMemo = new Map()
  const isPureProvedSubtree = (id, visiting = new Set()) => {
    if (pureMemo.has(id)) return pureMemo.get(id)
    if (visiting.has(id)) return false
    const lem = byId.get(id)
    if (!lem || !isClosed(lem.status)) {
      pureMemo.set(id, false)
      return false
    }
    visiting.add(id)
    const kids = childrenOf.get(id) || []
    const ok = kids.every(k => isPureProvedSubtree(k, visiting))
    visiting.delete(id)
    pureMemo.set(id, ok)
    return ok
  }

  // For each parent node, find its direct children that are purely proved subtrees.
  const provedKidsByParent = new Map()
  for (const l of lemmas || []) {
    const pKids = (childrenOf.get(l.id) || []).filter(cid => isPureProvedSubtree(cid))
    if (pKids.length > 0) {
      // Count unique descendants in those proved subtrees.
      const desc = new Set()
      const stack = [...pKids]
      while (stack.length > 0) {
        const cur = stack.pop()
        if (desc.has(cur)) continue
        desc.add(cur)
        for (const ch of childrenOf.get(cur) || []) stack.push(ch)
      }
      provedKidsByParent.set(l.id, { direct: pKids, allIds: desc })
    }
  }
  return { byId, childrenOf, parentsOf, provedKidsByParent }
}

function buildVisibleDag(lemmas, deps, collapsedParents, analysis) {
  const { provedKidsByParent, parentsOf } = analysis
  const hiddenIds = new Set()
  const clusterNodes = []
  const extraEdges = []

  // Collect every proved-subtree node hidden under collapsed parents,
  // unless it also has a visible uncollapsed parent.
  const candidateHidden = new Set()
  for (const pid of collapsedParents) {
    const info = provedKidsByParent.get(pid)
    if (!info) continue
    for (const id of info.allIds) candidateHidden.add(id)
  }
  for (const id of candidateHidden) {
    const ps = parentsOf.get(id) || []
    const hasVisibleOpenParent = ps.some(p => !candidateHidden.has(p) && !collapsedParents.has(p))
    if (!hasVisibleOpenParent) hiddenIds.add(id)
  }

  // Build clickable green cluster summary nodes for every visible collapsed parent.
  for (const pid of collapsedParents) {
    if (hiddenIds.has(pid)) continue
    const info = provedKidsByParent.get(pid)
    if (!info) continue
    const actuallyHidden = [...info.allIds].filter(id => hiddenIds.has(id))
    if (actuallyHidden.length === 0) continue
    const cid = `__cluster__:${pid}`
    clusterNodes.push({
      id: cid,
      name: `${actuallyHidden.length} proved ${actuallyHidden.length === 1 ? 'lemma' : 'lemmas'}`,
      status: 'proved',
      is_root: false,
      attempts_count: actuallyHidden.length,
      module_path: '',
      statement: `Click to expand ${actuallyHidden.length} proved helper ${actuallyHidden.length === 1 ? 'lemma' : 'lemmas'}`,
      code: '',
      isCluster: true,
      clusterParentId: pid,
      clusterCount: actuallyHidden.length
    })
    extraEdges.push({ parent: pid, child: cid })
  }

  const visibleLemmas = (lemmas || []).filter(l => !hiddenIds.has(l.id)).concat(clusterNodes)
  const visSet = new Set(visibleLemmas.map(l => l.id))
  const visibleDeps = (deps || []).filter(e => visSet.has(e.parent) && visSet.has(e.child)).concat(extraEdges)
  return { visibleLemmas, visibleDeps, hiddenCount: hiddenIds.size }
}

function statusColorVar(status) {
  if (status === 'verified' || status === 'proved') return 'var(--ui-green)'
  if (status === 'working' || status === 'running') return 'var(--ui-yellow)'
  if (status === 'disproved' || status === 'blocked' || status === 'failed' || status === 'error') return 'var(--ui-red)'
  return 'var(--ui-text-quaternary)'
}

function nodeFillColor(status, selected, isActiveTarget) {
  if (isActiveTarget) return 'color-mix(in srgb, var(--ui-yellow) 20%, var(--ui-bg-primary))'
  if (status === 'verified' || status === 'proved') {
    return selected
      ? 'color-mix(in srgb, var(--ui-green) 22%, var(--ui-bg-primary))'
      : 'color-mix(in srgb, var(--ui-green) 11%, var(--ui-bg-primary))'
  }
  if (status === 'working') {
    return selected
      ? 'color-mix(in srgb, var(--ui-yellow) 22%, var(--ui-bg-primary))'
      : 'color-mix(in srgb, var(--ui-yellow) 12%, var(--ui-bg-primary))'
  }
  if (status === 'disproved' || status === 'blocked') {
    return selected
      ? 'color-mix(in srgb, var(--ui-red) 22%, var(--ui-bg-primary))'
      : 'color-mix(in srgb, var(--ui-red) 12%, var(--ui-bg-primary))'
  }
  return selected ? 'var(--ui-bg-tertiary)' : 'var(--ui-bg-primary)'
}

function nodeStrokeVar(status, selected, isActiveTarget) {
  if (selected) return 'var(--ui-accent)'
  if (isActiveTarget) return 'var(--ui-yellow)'
  if (status === 'verified' || status === 'proved') return 'var(--ui-green)'
  if (status === 'working') return 'var(--ui-yellow)'
  if (status === 'disproved' || status === 'blocked') return 'var(--ui-red)'
  return 'var(--ui-stroke-secondary)'
}

function lemmaMatchesActiveTargets(lemma, activeTargets) {
  if (!activeTargets || activeTargets.length === 0) return false
  const modFile = (lemma.module_path || '').split('/').pop() || ''
  return activeTargets.some(t => t === lemma.name || t === lemma.module_path || (modFile && t === modFile))
}

function wrapLemmaName(name, maxLine = 20) {
  const s = String(name || '')
  if (s.length <= maxLine) return [s]
  // Split cleanly on underscores, dots, or CamelCase transitions so long module/theorem names never overflow cards.
  const tokens = s.split(/(?<=_)|(?<=\.)|(?<=[a-z0-9])(?=[A-Z])/).filter(Boolean)
  let line1 = ''
  let i = 0
  while (i < tokens.length) {
    const candidate = line1 + tokens[i]
    if (candidate.length > maxLine && line1) break
    if (candidate.length > maxLine) {
      line1 = candidate.slice(0, maxLine)
      const leftover = candidate.slice(maxLine)
      const rest = leftover + tokens.slice(i + 1).join('')
      const line2 = rest.length > maxLine ? `${rest.slice(0, maxLine - 1)}…` : rest
      return line2 ? [line1, line2] : [line1]
    }
    line1 = candidate
    i += 1
  }
  const rest = tokens.slice(i).join('')
  if (!rest) return [line1.length > maxLine ? `${line1.slice(0, maxLine - 1)}…` : line1]
  const line2 = rest.length > maxLine ? `${rest.slice(0, maxLine - 1)}…` : rest
  return [line1, line2]
}

function splitLeanImports(code) {
  const lines = String(code || '').split(/\r?\n/)
  const imports = []
  let idx = 0
  while (idx < lines.length) {
    const t = lines[idx].trim()
    if (t.startsWith('import ') || t === '') {
      if (t.startsWith('import ')) imports.push(t)
      idx += 1
    } else {
      break
    }
  }
  return { imports, body: lines.slice(idx).join('\n').trim() || String(code || '').trim() }
}

function extractLeanDocComment(code) {
  const m = String(code || '').match(/\/--([\s\S]*?)-\//)
  if (!m) return ''
  return m[1].replace(/\s+/g, ' ').trim()
}

function formatClockElapsed(startedAtSec) {
  if (!startedAtSec) return ''
  const sec = Math.max(0, Math.floor(Date.now() / 1000 - startedAtSec))
  const h = Math.floor(sec / 3600)
  const m = Math.floor((sec % 3600) / 60)
  const s = sec % 60
  const pad = n => String(n).padStart(2, '0')
  return h > 0 ? `${h}:${pad(m)}:${pad(s)}` : `${pad(m)}:${pad(s)}`
}

function LiveElapsedClock({ startedAt }) {
  const [, setTick] = useState(0)
  useEffect(() => {
    if (!startedAt) return
    const id = setInterval(() => setTick(t => t + 1), 1000)
    return () => clearInterval(id)
  }, [startedAt])
  if (!startedAt) return null
  return jsx('span', {
    className: 'font-mono text-[0.7rem] tabular-nums text-(--ui-text-tertiary)',
    children: formatClockElapsed(startedAt)
  })
}

function buildProofSummaryMarkdown(project) {
  const lv = project?.latest_verification
  const lines = [
    `# ${project.title}`,
    '',
    `- **Project:** \`${project.id}\``,
    `- **Status:** ${project.status} (${project.lemma_counts.closed}/${project.lemma_counts.total} lemmas proved)`,
    `- **Challenge SHA-256:** \`${project.challenge_sha256}\``
  ]
  if (lv) {
    lines.push(`- **Comparator gate:** ${lv.status} (${lv.mode})${lv.kernels?.length ? ` · kernels: ${lv.kernels.join(', ')}` : ''}`)
  }
  lines.push('', '## Locked Challenge', '', '```lean', (project.challenge_code || '').trim(), '```', '', '## Proved Lemmas', '')
  for (const l of project.lemmas || []) {
    const doc = extractLeanDocComment(l.code)
    lines.push(`- \`${l.name}\` (${l.status}, \`${l.module_path}\`)${doc ? ` — ${doc}` : ''}`)
  }
  return lines.join('\n')
}

function downloadLeanBundle(project) {
  const parts = [
    `-- ============================================================================`,
    `-- Verified Proof Bundle: ${project.title}`,
    `-- Project: ${project.id} | Challenge SHA-256: ${project.challenge_sha256}`,
    `-- ============================================================================`,
    '',
    `-- >>> src/Challenge.lean <<<`,
    (project.challenge_code || '').trim(),
    ''
  ]
  for (const l of project.lemmas || []) {
    if (!l.code) continue
    if (String(l.module_path || '').startsWith('src/Wip/')) continue
    parts.push(`-- >>> ${l.module_path} (${l.name} — ${l.status}) <<<`, l.code.trim(), '')
  }
  const blob = new Blob([parts.join('\n')], { type: 'text/plain;charset=utf-8' })
  const url = URL.createObjectURL(blob)
  const a = document.createElement('a')
  a.href = url
  a.download = `${project.id || 'proof'}-verified.lean`
  document.body.appendChild(a)
  a.click()
  a.remove()
  setTimeout(() => URL.revokeObjectURL(url), 1000)
}

function formatUsd(usd) {
  const n = Number(usd || 0)
  if (!Number.isFinite(n) || n <= 0) return '$0.00'
  return n < 0.01 ? '<$0.01' : `$${n.toFixed(2)}`
}

function formatTokens(tok) {
  const n = Number(tok || 0)
  if (!Number.isFinite(n) || n <= 0) return '0 tok'
  if (n >= 1_000_000) return `${(n / 1_000_000).toFixed(2)}M tok`
  if (n >= 1_000) return `${Math.round(n / 1_000)}k tok`
  return `${Math.round(n)} tok`
}

function ProofDagView({ lemmas, deps, selectedId, onSelect, activeTargets = [], campaignRunning = false }) {
  const wrapRef = useRef(null)
  const svgRef = useRef(null)
  const [boxWidth, setBoxWidth] = useState(720)
  const [view, setView] = useState({ zoom: 1, panX: 0, panY: 0 })
  const [collapsedParents, setCollapsedParents] = useState(() => new Set())
  const [layoutChoice, setLayoutChoice] = useState('auto')
  const [hoveredId, setHoveredId] = useState(null)
  const [filterText, setFilterText] = useState('')
  const autoCollapsedKeyRef = useRef('')
  const dragRef = useRef(null)

  useEffect(() => {
    const el = wrapRef.current
    if (!el || typeof ResizeObserver === 'undefined') return
    const ro = new ResizeObserver(entries => {
      for (const entry of entries) {
        const w = Math.floor(entry.contentRect.width)
        if (w > 120) setBoxWidth(w)
      }
    })
    ro.observe(el)
    return () => ro.disconnect()
  }, [])

  const analysis = useMemo(() => analyzeProvedBranches(lemmas, deps), [lemmas, deps])

  // Auto-collapse proved subtrees once a DAG grows beyond 20 nodes (per project),
  // while leaving any manual expand/collapse toggles untouched thereafter.
  const projectKey = lemmas?.[0]?.project_id || ''
  useEffect(() => {
    if (!projectKey || !lemmas) return
    if (autoCollapsedKeyRef.current !== projectKey) {
      autoCollapsedKeyRef.current = projectKey
      setHoveredId(null)
      setFilterText('')
      setView({ zoom: 1, panX: 0, panY: 0 })
      if (lemmas.length > 20 && analysis.provedKidsByParent.size > 0) {
        setCollapsedParents(new Set(analysis.provedKidsByParent.keys()))
      } else {
        setCollapsedParents(new Set())
      }
    }
  }, [projectKey, lemmas?.length, analysis.provedKidsByParent])

  const { visibleLemmas, visibleDeps, hiddenCount } = useMemo(
    () => buildVisibleDag(lemmas, deps, collapsedParents, analysis),
    [lemmas, deps, collapsedParents, analysis]
  )

  const activeMode = layoutChoice === 'auto'
    ? (visibleLemmas.length > 16 ? 'radial' : 'layered')
    : layoutChoice

  const layout = useMemo(
    () => (activeMode === 'radial'
      ? layoutProofDagRadial(visibleLemmas, visibleDeps, boxWidth)
      : layoutProofDag(visibleLemmas, visibleDeps, boxWidth)),
    [activeMode, visibleLemmas, visibleDeps, boxWidth]
  )
  const layoutRef = useRef(layout)
  layoutRef.current = layout

  // Build adjacency & transitive focus chain for hover/selection spotlighting.
  const graphAdj = useMemo(() => {
    const kids = new Map()
    const pars = new Map()
    const nodeById = new Map()
    for (const n of layout.nodes) {
      kids.set(n.lemma.id, [])
      pars.set(n.lemma.id, [])
      nodeById.set(n.lemma.id, n)
    }
    for (const e of layout.edges) {
      if (kids.has(e.parent) && pars.has(e.child)) {
        kids.get(e.parent).push(e.child)
        pars.get(e.child).push(e.parent)
      }
    }
    return { kids, pars, nodeById }
  }, [layout.nodes, layout.edges])

  const focusId = hoveredId && graphAdj.nodeById.has(hoveredId)
    ? hoveredId
    : (selectedId && graphAdj.nodeById.has(selectedId) ? selectedId : null)

  const focusInfo = useMemo(() => {
    if (!focusId) return null
    const direct = new Set([focusId])
    for (const p of graphAdj.pars.get(focusId) || []) direct.add(p)
    for (const c of graphAdj.kids.get(focusId) || []) direct.add(c)

    const ancestors = new Set([focusId])
    const aStack = [focusId]
    while (aStack.length > 0) {
      const cur = aStack.pop()
      for (const p of graphAdj.pars.get(cur) || []) {
        if (!ancestors.has(p)) {
          ancestors.add(p)
          aStack.push(p)
        }
      }
    }

    const descendants = new Set([focusId])
    const dStack = [focusId]
    while (dStack.length > 0) {
      const cur = dStack.pop()
      for (const c of graphAdj.kids.get(cur) || []) {
        if (!descendants.has(c)) {
          descendants.add(c)
          dStack.push(c)
        }
      }
    }

    const allInChain = new Set([...ancestors, ...descendants])
    return { focusId, direct, ancestors, descendants, allInChain }
  }, [focusId, graphAdj])

  const searchMatches = useMemo(() => {
    const q = filterText.trim().toLowerCase()
    if (!q) return null
    const set = new Set()
    for (const n of layout.nodes) {
      const hay = `${n.lemma.name || ''} ${n.lemma.module_path || ''}`.toLowerCase()
      if (hay.includes(q)) set.add(n.lemma.id)
    }
    return set
  }, [filterText, layout.nodes])

  const toggleBranch = parentId => {
    setCollapsedParents(prev => {
      const next = new Set(prev)
      if (next.has(parentId)) next.delete(parentId)
      else next.add(parentId)
      return next
    })
  }
  const collapseAllProved = () => {
    setCollapsedParents(new Set(analysis.provedKidsByParent.keys()))
    setView({ zoom: 1, panX: 0, panY: 0 })
  }
  const expandAll = () => {
    setCollapsedParents(new Set())
    setView({ zoom: 1, panX: 0, panY: 0 })
  }
  const switchLayoutMode = nextMode => {
    setLayoutChoice(nextMode)
    setView({ zoom: 1, panX: 0, panY: 0 })
  }

  const clampZoom = z => Math.max(0.25, Math.min(6.0, Number(z.toFixed(3))))

  // Google-Maps-style non-passive wheel zoom anchored right under the mouse cursor.
  useEffect(() => {
    const svg = svgRef.current
    if (!svg) return
    const handleWheel = e => {
      e.preventDefault()
      const rect = svg.getBoundingClientRect()
      if (!rect.width || !rect.height) return
      const fx = Math.max(0, Math.min(1, (e.clientX - rect.left) / rect.width))
      const fy = Math.max(0, Math.min(1, (e.clientY - rect.top) / rect.height))
      const factor = Math.exp(-e.deltaY * 0.0018)
      const curLayout = layoutRef.current
      setView(prev => {
        const nextZoom = clampZoom(prev.zoom * factor)
        if (nextZoom === prev.zoom) return prev
        const oldW = curLayout.width / prev.zoom
        const oldH = curLayout.height / prev.zoom
        const oldX = (curLayout.width - oldW) / 2 - prev.panX
        const oldY = (curLayout.height - oldH) / 2 - prev.panY
        const wx = oldX + fx * oldW
        const wy = oldY + fy * oldH
        const newW = curLayout.width / nextZoom
        const newH = curLayout.height / nextZoom
        const newX = wx - fx * newW
        const newY = wy - fy * newH
        return {
          zoom: nextZoom,
          panX: (curLayout.width - newW) / 2 - newX,
          panY: (curLayout.height - newH) / 2 - newY
        }
      })
    }
    svg.addEventListener('wheel', handleWheel, { passive: false })
    return () => svg.removeEventListener('wheel', handleWheel)
  }, [lemmas?.length])

  if (!lemmas || lemmas.length === 0) {
    return jsx(EmptyState, {
      title: 'No lemmas registered',
      description: 'Create a project or add lemmas to inspect the proof dependency graph.'
    })
  }

  const resetView = () => setView({ zoom: 1, panX: 0, panY: 0 })

  const zoomBy = factor =>
    setView(prev => ({ ...prev, zoom: clampZoom(prev.zoom * factor) }))

  const focusOnNode = node => {
    if (!node) return
    const targetZoom = layout.compact ? 2.6 : 1.7
    setView({
      zoom: targetZoom,
      panX: layout.width / 2 - node.cx,
      panY: layout.height / 2 - node.cy
    })
  }

  const focusActive = () => {
    const targets = layout.nodes.filter(
      n => lemmaMatchesActiveTargets(n.lemma, activeTargets) || n.lemma.status === 'working' || n.lemma.status === 'open'
    )
    if (targets.length === 0) {
      resetView()
      return
    }
    const cx = targets.reduce((s, n) => s + n.cx, 0) / targets.length
    const cy = targets.reduce((s, n) => s + n.cy, 0) / targets.length
    const targetZoom = layout.nodes.length > 24 ? 2.1 : layout.nodes.length > 10 ? 1.65 : 1.3
    setView({
      zoom: targetZoom,
      panX: (layout.width / 2 - cx) * 0.92,
      panY: (layout.height / 2 - cy) * 0.92
    })
  }

  const onPointerDown = e => {
    if (e.button !== 0) return
    if (e.target && e.target.closest && e.target.closest('g[role="button"]')) return
    dragRef.current = { x: e.clientX, y: e.clientY, px: view.panX, py: view.panY, moved: false }
  }
  const onPointerMove = e => {
    const drag = dragRef.current
    if (!drag) return
    const dx = e.clientX - drag.x
    const dy = e.clientY - drag.y
    if (Math.hypot(dx, dy) > 3) drag.moved = true
    const svg = svgRef.current
    const rect = svg ? svg.getBoundingClientRect() : null
    const scaleX = rect && rect.width ? (layout.width / view.zoom) / rect.width : 1 / view.zoom
    const scaleY = rect && rect.height ? (layout.height / view.zoom) / rect.height : 1 / view.zoom
    const nextPanX = drag.px + dx * scaleX
    const nextPanY = drag.py + dy * scaleY
    setView(prev => ({ ...prev, panX: nextPanX, panY: nextPanY }))
  }
  const onPointerUp = () => {
    dragRef.current = null
  }
  const onDoubleClick = e => {
    if (e.target && e.target.closest && e.target.closest('g[role="button"]')) return
    const svg = svgRef.current
    const rect = svg ? svg.getBoundingClientRect() : null
    if (!rect || !rect.width || !rect.height) {
      zoomBy(1.35)
      return
    }
    const fx = Math.max(0, Math.min(1, (e.clientX - rect.left) / rect.width))
    const fy = Math.max(0, Math.min(1, (e.clientY - rect.top) / rect.height))
    setView(prev => {
      const nextZoom = clampZoom(prev.zoom * 1.35)
      const oldW = layout.width / prev.zoom
      const oldH = layout.height / prev.zoom
      const oldX = (layout.width - oldW) / 2 - prev.panX
      const oldY = (layout.height - oldH) / 2 - prev.panY
      const wx = oldX + fx * oldW
      const wy = oldY + fy * oldH
      const newW = layout.width / nextZoom
      const newH = layout.height / nextZoom
      return {
        zoom: nextZoom,
        panX: (layout.width - newW) / 2 - (wx - fx * newW),
        panY: (layout.height - newH) / 2 - (wy - fy * newH)
      }
    })
  }

  const vbW = layout.width / view.zoom
  const vbH = layout.height / view.zoom
  const vbX = (layout.width - vbW) / 2 - view.panX
  const vbY = (layout.height - vbH) / 2 - view.panY
  const reduceMotion = typeof window !== 'undefined' && Boolean(window.matchMedia?.('(prefers-reduced-motion: reduce)')?.matches)

  const edgeCount = layout.edges.length
  const baseEdgeOpacity = edgeCount > 180 ? 0.11 : edgeCount > 80 ? 0.17 : edgeCount > 28 ? 0.30 : 0.68
  const showAmbientArrows = edgeCount <= 48 && !layout.compact
  const focusedNode = focusId ? graphAdj.nodeById.get(focusId) : null

  return jsxs('div', {
    ref: wrapRef,
    className: 'relative w-full rounded-md border border-(--ui-stroke-secondary) bg-(--ui-bg-secondary)/40 p-2',
    style: { width: '100%', minHeight: '340px', overflow: 'hidden' },
    children: [
      jsxs('div', {
        className: 'mb-2 flex flex-wrap items-center justify-between gap-2 px-1 text-[0.7rem] text-(--ui-text-tertiary)',
        children: [
          jsxs('div', {
            className: 'flex flex-wrap items-center gap-3',
            children: [
              jsxs('span', { className: 'inline-flex items-center gap-1.5', children: [jsx(ColorDot, { tone: 'good' }), 'Proved'] }),
              jsxs('span', { className: 'inline-flex items-center gap-1.5', children: [jsx(ColorDot, { tone: 'warn' }), 'Working'] }),
              jsxs('span', { className: 'inline-flex items-center gap-1.5', children: [jsx(ColorDot, { tone: 'muted' }), 'Open'] }),
              jsxs('span', { className: 'inline-flex items-center gap-1.5', children: [jsx(ColorDot, { tone: 'bad' }), 'Disproved / Blocked'] }),
              jsx('span', {
                className: 'font-mono text-[0.68rem] tabular-nums text-(--ui-text-quaternary)',
                children: `${visibleLemmas.length}${hiddenCount > 0 ? ` (+${hiddenCount} collapsed)` : ''} nodes · ${edgeCount} edges`
              })
            ]
          }),
          jsxs('div', {
            className: 'flex flex-wrap items-center gap-1',
            children: [
              jsx(Input, {
                value: filterText,
                onChange: e => setFilterText(e.target.value),
                onKeyDown: e => {
                  if (e.key === 'Enter' && searchMatches && searchMatches.size > 0) {
                    const firstId = [...searchMatches][0]
                    const node = graphAdj.nodeById.get(firstId)
                    if (node) {
                      onSelect(firstId)
                      focusOnNode(node)
                    }
                  } else if (e.key === 'Escape') {
                    setFilterText('')
                  }
                },
                placeholder: 'Filter lemmas…',
                'aria-label': 'Filter lemmas in proof graph',
                style: { width: '132px', height: '24px', fontSize: '11px', padding: '0 8px' }
              }),
              searchMatches
                ? jsx('span', {
                    className: 'px-1 font-mono text-[0.68rem] tabular-nums text-(--ui-text-secondary)',
                    children: `${searchMatches.size}/${layout.nodes.length}`
                  })
                : null,
              jsxs('div', {
                className: 'inline-flex items-center rounded border border-(--ui-stroke-secondary) p-0.5',
                role: 'group',
                'aria-label': 'Graph layout mode',
                children: [
                  jsx(Button, {
                    size: 'xs',
                    variant: activeMode === 'radial' ? 'secondary' : 'ghost',
                    onClick: () => switchLayoutMode('radial'),
                    children: 'Radial'
                  }),
                  jsx(Button, {
                    size: 'xs',
                    variant: activeMode === 'layered' ? 'secondary' : 'ghost',
                    onClick: () => switchLayoutMode('layered'),
                    children: 'Layered'
                  })
                ]
              }),
              jsx(Button, {
                size: 'xs',
                variant: 'ghost',
                onClick: () => zoomBy(0.8),
                'aria-label': 'Zoom out',
                children: '−'
              }),
              jsx('span', {
                className: 'min-w-[36px] text-center font-mono text-[0.68rem] tabular-nums',
                children: `${Math.round(view.zoom * 100)}%`
              }),
              jsx(Button, {
                size: 'xs',
                variant: 'ghost',
                onClick: () => zoomBy(1.25),
                'aria-label': 'Zoom in',
                children: '+'
              }),
              jsx(Button, { size: 'xs', variant: 'ghost', onClick: resetView, children: 'Fit' }),
              analysis.provedKidsByParent.size > 0
                ? hiddenCount > 0
                  ? jsx(Button, { size: 'xs', variant: 'ghost', onClick: expandAll, children: `Expand all (+${hiddenCount})` })
                  : jsx(Button, { size: 'xs', variant: 'ghost', onClick: collapseAllProved, children: 'Collapse proved' })
                : null,
              lemmas.some(l => l.status === 'working' || l.status === 'open')
                ? jsx(Button, { size: 'xs', variant: 'ghost', onClick: focusActive, children: 'Focus active' })
                : null
            ]
          })
        ]
      }),
      jsxs('svg', {
        ref: svgRef,
        viewBox: `${vbX} ${vbY} ${vbW} ${vbH}`,
        className: 'block select-none',
        style: {
          display: 'block',
          width: '100%',
          height: layout.mode === 'radial' ? '520px' : 'auto',
          minHeight: layout.mode === 'radial' ? '440px' : '280px',
          maxHeight: layout.mode === 'radial' ? '580px' : '500px',
          cursor: dragRef.current ? 'grabbing' : 'grab'
        },
        onPointerDown,
        onPointerMove,
        onPointerUp,
        onPointerLeave: () => {
          onPointerUp()
          setHoveredId(null)
        },
        onDoubleClick,
        role: 'img',
        'aria-label': 'Proof dependency graph',
        children: [
          jsxs('defs', {
            children: [
              jsx('marker', {
                id: 'pf-arrow',
                viewBox: '0 0 10 10',
                refX: '8',
                refY: '5',
                markerWidth: '5.5',
                markerHeight: '5.5',
                orient: 'auto-start-reverse',
                children: jsx('path', {
                  d: 'M 0 1 L 10 5 L 0 9 z',
                  fill: 'var(--ui-text-tertiary)'
                })
              }),
              jsx('marker', {
                id: 'pf-arrow-accent',
                viewBox: '0 0 10 10',
                refX: '8',
                refY: '5',
                markerWidth: '6',
                markerHeight: '6',
                orient: 'auto-start-reverse',
                children: jsx('path', {
                  d: 'M 0 1 L 10 5 L 0 9 z',
                  fill: 'var(--ui-accent)'
                })
              }),
              jsx('clipPath', {
                id: 'pf-card-clip-lg',
                children: jsx('rect', { x: 24, y: 4, width: 166, height: 58, rx: 2 })
              }),
              jsx('clipPath', {
                id: 'pf-card-clip-sm',
                children: jsx('rect', { x: 20, y: 2, width: 122, height: 40, rx: 2 })
              })
            ]
          }),
          // Concentric depth guides in Radial mode.
          layout.mode === 'radial' && layout.rings.length > 0
            ? layout.rings.map(ring =>
                jsxs(
                  'g',
                  {
                    style: { pointerEvents: 'none' },
                    children: [
                      jsx('circle', {
                        cx: layout.cx,
                        cy: layout.cy,
                        r: ring.radius,
                        fill: 'none',
                        stroke: 'var(--ui-stroke-secondary)',
                        strokeOpacity: 0.28,
                        strokeWidth: 1,
                        strokeDasharray: '4 6'
                      }),
                      jsx('text', {
                        x: layout.cx + 6,
                        y: layout.cy - ring.radius - 4,
                        fill: 'var(--ui-text-quaternary)',
                        fontSize: Math.max(9, Math.min(12, layout.width * 0.011)),
                        fontFamily: 'var(--font-mono, monospace)',
                        children: `L${ring.depth} (${ring.count})`
                      })
                    ]
                  },
                  `ring-${ring.depth}`
                )
              )
            : null,
          // Edges layer: ambient bundled arcs at rest, sharp illuminated chains on hover/selection.
          layout.edges.map(edge => {
            const isProved = edge.childStatus === 'proved' || edge.childStatus === 'verified'
            const isWorking = edge.childStatus === 'working'
            const isBad = edge.childStatus === 'disproved' || edge.childStatus === 'blocked'
            const isDirect = focusInfo && (edge.parent === focusInfo.focusId || edge.child === focusInfo.focusId)
            const isAncestorEdge = focusInfo && focusInfo.ancestors.has(edge.parent) && focusInfo.ancestors.has(edge.child)
            const isDescEdge = focusInfo && focusInfo.descendants.has(edge.parent) && focusInfo.descendants.has(edge.child)
            const isSearchEdge = searchMatches && (searchMatches.has(edge.parent) || searchMatches.has(edge.child))

            let stroke = isProved
              ? 'var(--ui-green)'
              : isWorking
                ? 'var(--ui-yellow)'
                : isBad
                  ? 'var(--ui-red)'
                  : 'var(--ui-stroke-secondary)'
            let strokeOpacity = baseEdgeOpacity
            let strokeWidth = edgeCount > 120 ? 1.0 : 1.45
            let markerEnd = showAmbientArrows ? 'url(#pf-arrow)' : undefined

            if (focusInfo) {
              if (isDirect) {
                stroke = edge.child === focusInfo.focusId ? 'var(--ui-accent)' : stroke
                strokeOpacity = 0.96
                strokeWidth = 2.2
                markerEnd = edge.child === focusInfo.focusId ? 'url(#pf-arrow-accent)' : 'url(#pf-arrow)'
              } else if (isAncestorEdge) {
                stroke = 'var(--ui-accent)'
                strokeOpacity = 0.62
                strokeWidth = 1.6
              } else if (isDescEdge) {
                strokeOpacity = 0.42
                strokeWidth = 1.25
              } else {
                strokeOpacity = 0.03
                strokeWidth = 0.8
                markerEnd = undefined
              }
            } else if (searchMatches) {
              strokeOpacity = isSearchEdge ? 0.55 : 0.04
              strokeWidth = isSearchEdge ? 1.5 : 0.8
            }

            const animateFlow = campaignRunning && isWorking && !reduceMotion && (!focusInfo || isDirect || isDescEdge)
            return jsxs(
              'path',
              {
                d: edge.d,
                fill: 'none',
                stroke,
                strokeOpacity,
                strokeWidth,
                strokeDasharray: isProved ? undefined : '5 4',
                markerEnd,
                style: { pointerEvents: 'none' },
                children: animateFlow
                  ? jsx('animate', {
                      attributeName: 'stroke-dashoffset',
                      from: '18',
                      to: '0',
                      dur: '1.8s',
                      repeatCount: 'indefinite'
                    })
                  : null
              },
              edge.key
            )
          }),
          // Nodes layer: constellation hubs+dots for dense radial graphs, crisp clipped cards otherwise.
          layout.nodes.map(node => {
            const { lemma, x, y, w, h, cx, cy, r } = node
            const selected = lemma.id === selectedId
            const isHovered = lemma.id === hoveredId
            const isActiveTarget = lemmaMatchesActiveTargets(lemma, activeTargets)
            const isBreathing = isActiveTarget || (campaignRunning && lemma.status === 'working' && !lemma.is_root)
            const meta = statusMeta(lemma.status)
            const accentColor = isActiveTarget ? 'var(--ui-yellow)' : statusColorVar(lemma.status)
            const docHint = extractLeanDocComment(lemma.code)
            const branchInfo = analysis.provedKidsByParent.get(lemma.id)
            const isBranchCollapsed = collapsedParents.has(lemma.id)

            let nodeOpacity = 1
            if (focusInfo) {
              if (focusInfo.direct.has(lemma.id)) nodeOpacity = 1
              else if (focusInfo.allInChain.has(lemma.id)) nodeOpacity = 0.72
              else nodeOpacity = 0.14
            } else if (searchMatches) {
              nodeOpacity = searchMatches.has(lemma.id) ? 1 : 0.14
            }

            const handleNodeClick = () => {
              haptic('tap')
              if (lemma.isCluster) toggleBranch(lemma.clusterParentId)
              else onSelect(lemma.id)
            }

            // Compact constellation dot rendering for dense radial graphs (>26 visible nodes).
            if (layout.mode === 'radial' && layout.compact) {
              const isRootNode = Boolean(lemma.is_root || node.layer === 0)
              const isSearchHit = Boolean(searchMatches && searchMatches.has(lemma.id))
              const isDirectFocus = Boolean(focusInfo && focusInfo.direct.has(lemma.id))
              const showLabel = isRootNode
                || lemma.isCluster
                || selected
                || isHovered
                || isDirectFocus
                || isSearchHit
                || isActiveTarget
                || lemma.status === 'working'
                || lemma.status === 'blocked'
                || lemma.status === 'disproved'
                || (node.layer === 1 && layout.rings[0]?.count <= 14 && !focusInfo)
                || view.zoom >= 2.15
              const rawTail = String(lemma.name || '').split('.').pop() || lemma.name
              const shortLabel = rawTail.length > 22 ? `${rawTail.slice(0, 21)}…` : rawTail
              const cosA = Math.cos(node.angle)
              const labelSide = isRootNode ? 'middle' : (cosA >= -0.15 ? 'start' : 'end')
              const labelDx = isRootNode ? 0 : (cosA >= -0.15 ? r + 6 : -(r + 6))
              const labelDy = isRootNode ? -(r + 8) : 3.5

              return jsxs(
                'g',
                {
                  transform: `translate(${cx.toFixed(1)}, ${cy.toFixed(1)})`,
                  opacity: nodeOpacity,
                  onMouseEnter: () => setHoveredId(lemma.id),
                  onMouseLeave: () => setHoveredId(prev => (prev === lemma.id ? null : prev)),
                  onClick: handleNodeClick,
                  style: { cursor: 'pointer' },
                  role: 'button',
                  tabIndex: 0,
                  onKeyDown: e => {
                    if (e.key === 'Enter' || e.key === ' ') {
                      e.preventDefault()
                      handleNodeClick()
                    }
                  },
                  children: [
                    jsx('title', {
                      children: `${lemma.name} (${meta.label}) · L${node.layer} · ${node.inDeg} parents · ${node.outDeg} deps\n${docHint || lemma.statement || ''}`
                    }),
                    // Invisible hit area so small leaves are effortless to hover/click.
                    jsx('circle', { r: Math.max(11, r + 4), fill: 'transparent' }),
                    isRootNode || selected || isHovered || isSearchHit
                      ? jsx('circle', {
                          r: r + 5,
                          fill: 'none',
                          stroke: selected || isHovered || isSearchHit ? 'var(--ui-accent)' : accentColor,
                          strokeOpacity: 0.55,
                          strokeWidth: 1.5
                        })
                      : null,
                    isBreathing && !reduceMotion
                      ? jsxs('circle', {
                          r,
                          fill: 'none',
                          stroke: accentColor,
                          strokeWidth: 1.6,
                          children: [
                            jsx('animate', { attributeName: 'r', from: String(r), to: String(r + 11), dur: '1.8s', repeatCount: 'indefinite' }),
                            jsx('animate', { attributeName: 'opacity', from: '0.85', to: '0', dur: '1.8s', repeatCount: 'indefinite' })
                          ]
                        })
                      : null,
                    jsx('circle', {
                      r,
                      fill: isRootNode
                        ? 'color-mix(in srgb, var(--ui-accent) 28%, var(--ui-bg-primary))'
                        : lemma.isCluster
                          ? 'color-mix(in srgb, var(--ui-green) 24%, var(--ui-bg-primary))'
                          : accentColor,
                      stroke: selected || isHovered
                        ? 'var(--ui-accent)'
                        : isRootNode
                          ? accentColor
                          : 'var(--ui-bg-primary)',
                      strokeDasharray: lemma.isCluster ? '3 2' : undefined,
                      strokeWidth: isRootNode ? 2.4 : (selected || isHovered ? 2.2 : 1.3)
                    }),
                    lemma.isCluster
                      ? jsx('text', {
                          y: 3.5,
                          textAnchor: 'middle',
                          fill: 'var(--ui-text-primary)',
                          fontSize: 8.5,
                          fontWeight: 700,
                          children: `+${lemma.clusterCount}`
                        })
                      : null,
                    showLabel
                      ? jsx('text', {
                          x: labelDx,
                          y: labelDy,
                          textAnchor: labelSide,
                          fill: selected || isHovered || isRootNode ? 'var(--ui-text-primary)' : 'var(--ui-text-secondary)',
                          fontSize: isRootNode ? 12 : (selected || isHovered ? 11 : 9.5),
                          fontWeight: isRootNode || selected || isHovered ? 700 : 500,
                          fontFamily: 'var(--font-mono, monospace)',
                          paintOrder: 'stroke',
                          stroke: 'var(--ui-bg-primary)',
                          strokeWidth: 3.2,
                          strokeLinejoin: 'round',
                          style: { pointerEvents: 'none' },
                          children: lemma.isCluster ? `▸ ${lemma.name}` : shortLabel
                        })
                      : null
                  ]
                },
                lemma.id
              )
            }

            // Cluster summary card (Layered or small Radial).
            if (lemma.isCluster) {
              return jsxs(
                'g',
                {
                  transform: `translate(${x}, ${y})`,
                  opacity: nodeOpacity,
                  onMouseEnter: () => setHoveredId(lemma.id),
                  onMouseLeave: () => setHoveredId(prev => (prev === lemma.id ? null : prev)),
                  onClick: handleNodeClick,
                  style: { cursor: 'pointer' },
                  role: 'button',
                  tabIndex: 0,
                  onKeyDown: e => {
                    if (e.key === 'Enter' || e.key === ' ') {
                      e.preventDefault()
                      handleNodeClick()
                    }
                  },
                  children: [
                    jsx('title', { children: lemma.statement }),
                    jsx('rect', {
                      width: w,
                      height: h,
                      rx: 8,
                      fill: 'color-mix(in srgb, var(--ui-green) 14%, var(--ui-bg-primary))',
                      stroke: 'var(--ui-green)',
                      strokeDasharray: '4 3',
                      strokeWidth: 1.5
                    }),
                    jsx('circle', { cx: 14, cy: h / 2 - 4, r: 4, fill: 'var(--ui-green)' }),
                    jsx('text', {
                      x: 24,
                      y: h / 2,
                      fill: 'var(--ui-text-primary)',
                      fontSize: layout.mode === 'radial' ? 10.5 : 11.5,
                      fontWeight: 600,
                      children: `▸ ${lemma.name}`
                    }),
                    h >= 54
                      ? jsx('text', {
                          x: 14,
                          y: 47,
                          fill: 'var(--ui-text-secondary)',
                          fontSize: 10,
                          children: 'Click to expand proved branch'
                        })
                      : null
                  ]
                },
                lemma.id
              )
            }

            // Card rendering (Layered mode OR small Radial <= 26 nodes) with strict CamelCase wrap + clipPath.
            const isSmallCard = w < 170
            const maxChars = isSmallCard ? 16 : 21
            const nameLines = wrapLemmaName(lemma.name, maxChars)
            const subLine = isSmallCard
              ? `${meta.label}${lemma.is_root ? ' · root' : ''}`
              : `${meta.label} · ${lemma.attempts_count} ${lemma.attempts_count === 1 ? 'try' : 'tries'}${lemma.is_root ? ' · root' : ''}`

            return jsxs(
              'g',
              {
                transform: `translate(${x}, ${y})`,
                opacity: nodeOpacity,
                onMouseEnter: () => setHoveredId(lemma.id),
                onMouseLeave: () => setHoveredId(prev => (prev === lemma.id ? null : prev)),
                onClick: handleNodeClick,
                style: { cursor: 'pointer' },
                role: 'button',
                tabIndex: 0,
                onKeyDown: e => {
                  if (e.key === 'Enter' || e.key === ' ') {
                    e.preventDefault()
                    handleNodeClick()
                  }
                },
                children: [
                  jsx('title', {
                    children: `${lemma.name} (${meta.label})\n${docHint || lemma.statement || ''}`
                  }),
                  jsx('rect', {
                    width: w,
                    height: h,
                    rx: 7,
                    fill: nodeFillColor(lemma.status, selected || isHovered, isActiveTarget),
                    stroke: nodeStrokeVar(lemma.status, selected || isHovered, isActiveTarget),
                    strokeWidth: selected || isHovered ? 2.25 : 1.35
                  }),
                  jsx('rect', {
                    x: 1,
                    y: 1,
                    width: 4.5,
                    height: h - 2,
                    rx: 2,
                    fill: accentColor
                  }),
                  isBreathing && !reduceMotion
                    ? jsxs('circle', {
                        cx: isSmallCard ? 13 : 16,
                        cy: isSmallCard ? 16 : 20,
                        r: 3.8,
                        fill: 'none',
                        stroke: accentColor,
                        strokeWidth: 1.5,
                        children: [
                          jsx('animate', { attributeName: 'r', from: '4', to: '10', dur: '1.8s', repeatCount: 'indefinite' }),
                          jsx('animate', { attributeName: 'opacity', from: '0.85', to: '0', dur: '1.8s', repeatCount: 'indefinite' })
                        ]
                      })
                    : null,
                  jsx('circle', {
                    cx: isSmallCard ? 13 : 16,
                    cy: isSmallCard ? 16 : 20,
                    r: 3.5,
                    fill: accentColor
                  }),
                  jsxs('g', {
                    clipPath: isSmallCard ? 'url(#pf-card-clip-sm)' : 'url(#pf-card-clip-lg)',
                    children: [
                      jsx('text', {
                        x: isSmallCard ? 22 : 26,
                        y: isSmallCard ? (nameLines.length > 1 ? 15 : 20) : (nameLines.length > 1 ? 19 : 24),
                        fill: 'var(--ui-text-primary)',
                        fontSize: isSmallCard ? 10 : 11,
                        fontWeight: 600,
                        fontFamily: 'var(--font-mono, monospace)',
                        children: nameLines[0]
                      }),
                      nameLines.length > 1
                        ? jsx('text', {
                            x: isSmallCard ? 22 : 26,
                            y: isSmallCard ? 26 : 32,
                            fill: 'var(--ui-text-primary)',
                            fontSize: isSmallCard ? 9.5 : 10.5,
                            fontWeight: 500,
                            fontFamily: 'var(--font-mono, monospace)',
                            children: nameLines[1]
                          })
                        : null,
                      jsx('text', {
                        x: isSmallCard ? 22 : 26,
                        y: isSmallCard ? 38 : (nameLines.length > 1 ? 49 : 46),
                        fill: 'var(--ui-text-secondary)',
                        fontSize: isSmallCard ? 9 : 10,
                        children: isActiveTarget ? `Active · ${subLine}` : subLine
                      })
                    ]
                  }),
                  branchInfo && !isSmallCard
                    ? jsxs('g', {
                        transform: `translate(${w - 46}, ${h - 20})`,
                        onClick: e => {
                          e.stopPropagation()
                          haptic('tap')
                          toggleBranch(lemma.id)
                        },
                        style: { cursor: 'pointer' },
                        children: [
                          jsx('title', {
                            children: isBranchCollapsed
                              ? `Expand ${branchInfo.allIds.size} proved helper(s)`
                              : `Collapse ${branchInfo.allIds.size} proved helper(s)`
                          }),
                          jsx('rect', {
                            width: 40,
                            height: 15,
                            rx: 4,
                            fill: 'color-mix(in srgb, var(--ui-green) 20%, var(--ui-bg-primary))',
                            stroke: 'var(--ui-green)',
                            strokeWidth: 0.9
                          }),
                          jsx('text', {
                            x: 20,
                            y: 11,
                            textAnchor: 'middle',
                            fill: 'var(--ui-text-primary)',
                            fontSize: 9,
                            fontWeight: 600,
                            children: isBranchCollapsed ? `▸ +${branchInfo.allIds.size}` : `▾ ${branchInfo.allIds.size}`
                          })
                        ]
                      })
                    : null
                ]
              },
              lemma.id
            )
          })
        ]
      }),
      // Floating bottom-left focus HUD so full names & dependency counts stay legible at any zoom.
      focusedNode
        ? jsxs('div', {
            className: 'pointer-events-none absolute bottom-3 left-3 max-w-[360px] rounded-md border border-(--ui-stroke-primary) bg-(--ui-bg-primary)/95 px-2.5 py-1.5 text-[0.72rem] shadow-sm',
            children: [
              jsxs('div', {
                className: 'flex items-center gap-1.5 font-mono font-semibold text-(--ui-text-primary)',
                children: [
                  jsx(ColorDot, {
                    tone: focusedNode.lemma.status === 'proved' || focusedNode.lemma.status === 'verified'
                      ? 'good'
                      : focusedNode.lemma.status === 'working'
                        ? 'warn'
                        : focusedNode.lemma.status === 'disproved' || focusedNode.lemma.status === 'blocked'
                          ? 'bad'
                          : 'muted'
                  }),
                  jsx('span', { className: 'truncate', children: focusedNode.lemma.name })
                ]
              }),
              jsxs('div', {
                className: 'mt-0.5 flex flex-wrap items-center gap-2 text-[0.68rem] tabular-nums text-(--ui-text-tertiary)',
                children: [
                  jsx('span', { children: statusMeta(focusedNode.lemma.status).label }),
                  jsx('span', { children: `L${focusedNode.layer}` }),
                  jsx('span', { children: `${focusedNode.inDeg} parent${focusedNode.inDeg === 1 ? '' : 's'}` }),
                  jsx('span', { children: `${focusedNode.outDeg} dep${focusedNode.outDeg === 1 ? '' : 's'}` }),
                  focusedNode.lemma.module_path
                    ? jsx('span', { className: 'truncate font-mono', children: focusedNode.lemma.module_path })
                    : null
                ]
              })
            ]
          })
        : null
    ]
  })
}

const EMPTY_MODEL = { provider: '', model: '', effort: '' }

function isInheritedModel(v) {
  return !v || (!String(v.model || '').trim() && !String(v.provider || '').trim() && !String(v.effort || '').trim())
}

function formatModelLabel(v, inheritLabel = 'Profile default') {
  if (isInheritedModel(v)) return inheritLabel
  const m = String(v.model || '').trim()
  const p = String(v.provider || '').trim()
  const e = String(v.effort || '').trim()
  const base = m ? (p ? `${p}: ${m}` : m) : inheritLabel
  const eff = e && typeof reasoningEffortLabel === 'function' ? reasoningEffortLabel(e) : e
  return eff ? `${base} · ${eff}` : base
}

function ModelPickerField({ value, onChange, compact = false }) {
  const [open, setOpen] = useState(false)
  const v = value || EMPTY_MODEL

  const controller = {
    allowSpeed: false,
    applyPreset: (preset, row) =>
      onChange({
        effort: preset?.effort ?? '',
        model: row?.model || '',
        provider: row?.provider || ''
      }),
    current: {
      effort: v.effort || '',
      fast: false,
      model: v.model || '',
      provider: v.provider || ''
    },
    presetFor: () => ({}),
    select: (model, provider) => onChange({ ...v, model: model || '', provider: provider || '' }),
    setOptions: (patch, row) => {
      if (patch?.effort === undefined) return
      onChange({
        effort: patch.effort || '',
        model: row?.model || v.model || '',
        provider: row?.provider || v.provider || ''
      })
    }
  }

  return jsxs(DropdownMenu, {
    open,
    onOpenChange: setOpen,
    children: [
      jsx(DropdownMenuTrigger, {
        asChild: true,
        children: jsxs(Button, {
          type: 'button',
          variant: 'outline',
          size: compact ? 'sm' : 'default',
          className: cn(
            compact ? 'h-8 max-w-56 justify-between gap-1.5 px-2.5 text-xs font-normal' : 'h-8 w-full justify-between gap-2 px-2.5 text-xs font-normal',
            isInheritedModel(v) && 'text-(--ui-text-tertiary)'
          ),
          children: [
            jsx('span', { className: 'min-w-0 truncate', children: formatModelLabel(v, compact ? 'Model: default' : 'Profile default') }),
            jsxs('span', {
              className: 'flex shrink-0 items-center gap-1',
              children: [
                !isInheritedModel(v)
                  ? jsx('span', {
                      role: 'button',
                      'aria-label': 'Reset model to profile default',
                      className: 'grid size-4 place-items-center rounded text-(--ui-text-tertiary) hover:text-foreground',
                      onClick: ev => {
                        ev.preventDefault()
                        ev.stopPropagation()
                        onChange(EMPTY_MODEL)
                      },
                      children: jsx(Codicon, { name: 'close', size: '0.7rem' })
                    })
                  : null,
                jsx(Codicon, { name: 'chevron-down', size: '0.7rem', className: 'opacity-50' })
              ]
            })
          ]
        })
      }),
      jsx(DropdownMenuContent, {
        align: compact ? 'end' : 'start',
        className: 'w-72 p-0',
        children: jsx(ModelMenuCloseContext.Provider, {
          value: () => setOpen(false),
          children: jsx(ModelCatalogMenu, { controller })
        })
      })
    ]
  })
}

function buildDraftChallengePrompt({ idea, reference, blind }) {
  const cleanIdea = (idea || '').trim()
  const cleanRef = (reference || '').trim()
  const lines = [
    'Load ONLY skill "proof-finder:proof-worker" and help me draft a Lean 4 Challenge.lean statement before we lock a proof project.',
    ''
  ]
  if (cleanIdea) {
    lines.push(`Goal / conjecture:\n${cleanIdea}`, '')
  } else {
    lines.push('Goal / conjecture: ', '')
  }
  if (cleanRef) {
    lines.push(`Reference / source: ${cleanRef}`, '')
  }
  lines.push(
    'Please follow Phase 0 of proof-finder:proof-worker:',
    '1. Work back and forth with me in plain language to pin down the definitions, ambient types, quantifiers, and edge cases.',
    '2. Use ONLY `lean_search` and `lean_check` (omit `project_id` to run in standalone Mathlib scratch mode) to check Mathlib names and type-check candidate statements, `#check`, and satisfiability `example`s. Do NOT invoke `lean`, `lake`, `wsl`, or `ssh` via `terminal`, and do NOT load other Lean or Windows/WSL skills.',
    '3. Once your proposed Challenge.lean (ending with `:= by sorry`) compiles and passes your sanity checks, call `proof_propose_challenge` (you may call it a second time if offering a distinct variant) and include each returned `::proof-draft{id="..."}` line on its own paragraph so I can review, edit, lock, and start proving with one click.',
    '4. Do NOT call `proof_create_project` directly while drafting — let me approve via the card or explicitly tell you to lock.'
  )
  if (blind) {
    lines.push('5. Pass `blind: true` to `proof_propose_challenge` and work blind on the proof itself: do not read or fetch any external solution files or proof text.')
  }
  return lines.join('\n')
}

function buildLockedProvingHandoff(project, { blind = false } = {}) {
  const lines = [
    `Challenge "${project.id}" (${project.title}) is now locked (Challenge.lean SHA-256: ${(project.challenge_sha256 || '').slice(0, 12)}).`,
    'Proceed with proving it following `proof-finder:proof-worker`:',
    '- Call `proof_status` first and emit `::proof-status{project="' + project.id + '"}` on its own line.',
    '- Use ONLY `proof_*` and `lean_*` tools for all Lean work (do not invoke `lean`, `lake`, `wsl`, or `ssh` via `terminal`).',
    '- Decompose non-trivial goals into clean helper lemmas under `src/Lemmas/` via `proof_decompose`, dispatch parallel `delegate_task` workers on independent open leaves, promote clean proofs via `proof_submit_lemma`, and finish with `proof_verify` once `src/Main.lean` is closed.'
  ]
  if (blind) {
    lines.push('- Work blind from Challenge.lean and Mathlib only (do not search the web or read external proof repos).')
  }
  return lines.join('\n')
}

function buildProveProjectPrompt(project) {
  return [
    `Load ONLY skill "proof-finder:proof-worker" and work on proof-finder project "${project.id}" (${project.title}).`,
    'Call `proof_status` first to read the locked theorem statement, existing lemmas, and any recorded dead ends.',
    'Use ONLY the `proof_*` and `lean_*` tools for all Lean work (do not run `lean`, `lake`, `wsl`, or `ssh` via `terminal`).',
    'Decompose non-trivial goals into clean helper lemmas under `src/Lemmas/` with `proof_decompose`, dispatch parallel `delegate_task` workers on independent open leaves, promote clean proofs via `proof_submit_lemma`, and finish with `proof_verify` once `src/Main.lean` is closed.'
  ].join('\n')
}

async function launchNewChatPrompt({
  prompt,
  title = 'Proof Finder',
  modelOverride = EMPTY_MODEL,
  autoSend = true,
  setTimeoutFn,
  clipboardWrite,
  onQueued
}) {
  const schedule = typeof setTimeoutFn === 'function' ? setTimeoutFn : (fn, ms) => window.setTimeout(fn, ms)
  const sleep = ms => new Promise(resolve => schedule(resolve, ms))
  haptic('tap')

  const hasModelOverride = !isInheritedModel(modelOverride)
  const canCreateSession = typeof host.request === 'function' && typeof host.openSession === 'function'

  // When a model/effort override is chosen (or when auto-sending via session.create),
  // mint a dedicated session pinned to that exact model without mutating profile defaults.
  if (canCreateSession && (hasModelOverride || autoSend)) {
    try {
      const createParams = { title }
      if (modelOverride?.model?.trim()) createParams.model = modelOverride.model.trim()
      if (modelOverride?.provider?.trim()) createParams.provider = modelOverride.provider.trim()
      if (modelOverride?.effort?.trim()) createParams.reasoning_effort = modelOverride.effort.trim()

      const created = await host.request('session.create', createParams)
      const runtimeId = created?.session_id
      const storedId = created?.stored_session_id || runtimeId

      if (runtimeId) {
        try {
          await host.request('session.title', { session_id: runtimeId, title })
        } catch {
          // Older gateways persist lazily on prompt.submit.
        }

        let opened = false
        if (storedId) {
          try {
            await host.openSession(storedId)
            opened = true
          } catch {
            // Retry opening after prompt.submit persists the row.
          }
        }

        await sleep(280)

        if (autoSend) {
          await host.request('prompt.submit', { session_id: runtimeId, text: prompt })
          if (!opened && storedId) {
            await host.openSession(storedId).catch(() => undefined)
          }
          if (onQueued) onQueued()
          return
        }

        if (storedId && typeof host.composer?.setDraft === 'function') {
          for (let i = 0; i < 20; i += 1) {
            const setOk = await host.composer.setDraft(storedId, prompt)
            if (setOk) {
              host.composer.focus?.(storedId)
              if (onQueued) onQueued()
              return
            }
            await sleep(85)
          }
        }
      }
    } catch {
      // Fall back to host.newChat() + composer below.
    }
  }

  if (typeof host.newChat === 'function') {
    host.newChat()
  } else {
    host.navigate('/')
  }

  let attempts = 0
  const maxAttempts = 35
  const tryDeliver = async () => {
    attempts += 1
    let ok = false
    try {
      if (autoSend && typeof host.composer?.submit === 'function') {
        ok = Boolean(host.composer.submit('new', prompt))
      } else if (typeof host.composer?.setDraft === 'function') {
        ok = Boolean(await host.composer.setDraft('new', prompt))
        if (ok && typeof host.composer?.focus === 'function') {
          host.composer.focus('new')
        }
      }
    } catch {
      ok = false
    }

    if (ok) {
      if (onQueued) onQueued()
      return
    }
    if (attempts < maxAttempts) {
      schedule(() => {
        void tryDeliver()
      }, 85)
      return
    }
    if (typeof clipboardWrite === 'function') {
      try {
        await clipboardWrite(prompt)
        host.notify({ kind: 'info', message: 'Opened a new chat and copied the prompt to your clipboard — paste to start.' })
        return
      } catch {
        // fall through to warning toast
      }
    }
    host.notify({ kind: 'warning', message: 'Opened a new chat, but the composer was not ready. Try again from Proofs.' })
  }

  schedule(() => {
    void tryDeliver()
  }, 110)
}

function NewProjectDialog({
  open,
  onOpenChange,
  initialMode = 'chat',
  modelOverride,
  onModelOverrideChange,
  rest,
  onCreated,
  launchChat
}) {
  const t = usePluginI18n(ID)
  const [mode, setMode] = useState(initialMode)
  const [idea, setIdea] = useState('')
  const [reference, setReference] = useState('')
  const [blindMode, setBlindMode] = useState(false)
  const [slug, setSlug] = useState('')
  const [title, setTitle] = useState('')
  const [description, setDescription] = useState('')
  const [challengeCode, setChallengeCode] = useState(DEFAULT_CHALLENGE)
  const [errMsg, setErrMsg] = useState('')

  useEffect(() => {
    if (open) {
      setMode(initialMode || 'chat')
      setErrMsg('')
    }
  }, [open, initialMode])

  const createMut = useMutation({
    mutationFn: body => rest('/projects', { method: 'POST', body, timeoutMs: 180_000 }),
    onSuccess: data => {
      setErrMsg('')
      onOpenChange(false)
      setSlug('')
      setTitle('')
      setDescription('')
      host.notify({ kind: 'success', message: t('projectCreated', data.project.id) })
      onCreated(data.project.id)
    },
    onError: err => {
      setErrMsg(err?.message || String(err))
    }
  })

  const submitExplicit = e => {
    e.preventDefault()
    if (!slug.trim() || !challengeCode.trim()) {
      setErrMsg(t('requiredFields'))
      return
    }
    createMut.mutate({
      project_id: slug.trim().toLowerCase(),
      title: title.trim() || slug.trim(),
      description: description.trim(),
      challenge_code: challengeCode
    })
  }

  const startDraftInChat = ({ autoSend }) => {
    const cleanIdea = idea.trim()
    const hasIdea = Boolean(cleanIdea)
    const prompt = buildDraftChallengePrompt({ idea, reference, blind: blindMode })
    const shortTitle = hasIdea ? `Draft Challenge: ${cleanIdea.slice(0, 44)}` : 'Draft Lean 4 Challenge'
    onOpenChange(false)
    setIdea('')
    setReference('')
    void launchChat({
      prompt,
      title: shortTitle,
      modelOverride,
      autoSend: autoSend && hasIdea,
      onQueued: () => {
        host.notify({
          kind: 'info',
          message: autoSend && hasIdea ? t('draftChatStarted') : t('draftChatPrefilled')
        })
      }
    })
  }

  return jsx(Dialog, {
    open,
    onOpenChange,
    children: jsxs(DialogContent, {
      className: 'max-w-xl',
      children: [
        jsxs(DialogHeader, {
          children: [
            jsx(DialogTitle, { children: t('newProjectTitle') }),
            jsx(DialogDescription, {
              children: mode === 'chat' ? t('draftProjectDesc') : t('newProjectDesc')
            })
          ]
        }),
        jsx(Tabs, {
          value: mode,
          onValueChange: v => {
            setMode(v)
            setErrMsg('')
          },
          children: jsxs(TabsList, {
            children: [
              jsx(TabsTrigger, { value: 'chat', children: 'Draft in chat' }),
              jsx(TabsTrigger, { value: 'explicit', children: 'Explicit Lean challenge' })
            ]
          })
        }),
        mode === 'chat'
          ? jsxs('form', {
              onSubmit: e => {
                e.preventDefault()
                startDraftInChat({ autoSend: true })
              },
              className: 'flex flex-col gap-3',
              children: [
                jsxs('label', {
                  className: 'flex flex-col gap-1 text-xs text-(--ui-text-secondary)',
                  children: [
                    jsx('span', { children: 'Describe what you want to prove (plain English or math)' }),
                    jsx(Textarea, {
                      value: idea,
                      onChange: e => setIdea(e.target.value),
                      rows: 5,
                      placeholder:
                        'Example: Every even-length Barker sequence of +1/-1 entries has length 2 or 4. Help me formalize this cleanly in Lean 4 and check edge cases before locking it.'
                    })
                  ]
                }),
                jsxs('label', {
                  className: 'flex flex-col gap-1 text-xs text-(--ui-text-secondary)',
                  children: [
                    jsx('span', { children: 'Reference URL or notes (optional)' }),
                    jsx(Input, {
                      value: reference,
                      onChange: e => setReference(e.target.value),
                      placeholder: 'https://arxiv.org/... or benchmark problem name'
                    })
                  ]
                }),
                jsxs('div', {
                  className: 'flex flex-col gap-1 text-xs text-(--ui-text-secondary)',
                  children: [
                    jsx('span', { children: 'Model & reasoning effort' }),
                    jsx(ModelPickerField, {
                      value: modelOverride,
                      onChange: onModelOverrideChange
                    })
                  ]
                }),
                jsxs('label', {
                  className: 'flex cursor-pointer items-center gap-2 text-xs text-(--ui-text-secondary)',
                  children: [
                    jsx('input', {
                      type: 'checkbox',
                      checked: blindMode,
                      onChange: e => setBlindMode(e.target.checked),
                      className: 'h-3.5 w-3.5 rounded border border-(--ui-stroke-primary)'
                    }),
                    jsx('span', { children: 'Work blind on the proof (do not inspect external solution code)' })
                  ]
                }),
                jsx('div', {
                  className: 'rounded-md border border-(--ui-stroke-secondary) bg-(--ui-bg-secondary)/40 px-2.5 py-2 text-[0.72rem] text-(--ui-text-tertiary)',
                  children:
                    'Starts a new chat to refine definitions and edge cases against Mathlib with you, then locks Challenge.lean only after you approve it.'
                }),
                jsxs(DialogFooter, {
                  children: [
                    jsx(Button, {
                      type: 'button',
                      variant: 'outline',
                      size: 'sm',
                      onClick: () => onOpenChange(false),
                      children: 'Cancel'
                    }),
                    jsx(Button, {
                      type: 'button',
                      variant: 'secondary',
                      size: 'sm',
                      onClick: () => startDraftInChat({ autoSend: false }),
                      children: 'Edit in composer'
                    }),
                    jsx(Button, {
                      type: 'submit',
                      size: 'sm',
                      children: idea.trim() ? 'Start drafting in chat' : 'Open chat draft'
                    })
                  ]
                })
              ]
            })
          : jsxs('form', {
              onSubmit: submitExplicit,
              className: 'flex flex-col gap-3',
              children: [
                jsxs('div', {
                  className: 'grid grid-cols-2 gap-2',
                  children: [
                    jsxs('label', {
                      className: 'flex flex-col gap-1 text-xs text-(--ui-text-secondary)',
                      children: [
                        jsx('span', { children: 'Project slug' }),
                        jsx(Input, {
                          value: slug,
                          onChange: e => setSlug(e.target.value),
                          placeholder: 'inf-primes'
                        })
                      ]
                    }),
                    jsxs('label', {
                      className: 'flex flex-col gap-1 text-xs text-(--ui-text-secondary)',
                      children: [
                        jsx('span', { children: 'Title' }),
                        jsx(Input, {
                          value: title,
                          onChange: e => setTitle(e.target.value),
                          placeholder: 'Infinitely many primes'
                        })
                      ]
                    })
                  ]
                }),
                jsxs('label', {
                  className: 'flex flex-col gap-1 text-xs text-(--ui-text-secondary)',
                  children: [
                    jsx('span', { children: 'Notes / initial guidance (optional — injected into Open Research rounds)' }),
                    jsx(Textarea, {
                      value: description,
                      onChange: e => setDescription(e.target.value),
                      rows: 2,
                      placeholder: 'Source paper, seed proof outline, or benchmark id (omitted from prompts when Blind: On)'
                    })
                  ]
                }),
                jsxs('label', {
                  className: 'flex flex-col gap-1 text-xs text-(--ui-text-secondary)',
                  children: [
                    jsx('span', { children: 'Challenge.lean (statement locked by SHA-256)' }),
                    jsx(Textarea, {
                      value: challengeCode,
                      onChange: e => setChallengeCode(e.target.value),
                      rows: 8,
                      className: 'font-mono text-xs'
                    })
                  ]
                }),
                errMsg
                  ? jsx('div', { className: 'text-xs text-destructive', children: errMsg })
                  : null,
                jsxs(DialogFooter, {
                  children: [
                    jsx(Button, {
                      type: 'button',
                      variant: 'outline',
                      size: 'sm',
                      onClick: () => onOpenChange(false),
                      children: 'Cancel'
                    }),
                    jsx(Button, {
                      type: 'submit',
                      size: 'sm',
                      disabled: createMut.isPending,
                      children: createMut.isPending ? 'Scaffolding…' : 'Create project'
                    })
                  ]
                })
              ]
            })
      ]
    })
  })
}

function LemmaInspector({ project, lemmaId, modelOverride, rest, launchChat, campaignRunning = false }) {
  const t = usePluginI18n(ID)
  const qc = useQueryClient()
  const [checkResult, setCheckResult] = useState(null)
  const [showImports, setShowImports] = useState(false)

  const lemmaActive = Boolean(campaignRunning || isProjectActive(project))

  const lemmaQuery = useQuery({
    queryKey: [ID, 'lemma', lemmaId],
    enabled: Boolean(lemmaId),
    queryFn: () => rest(`/lemmas/${encodeURIComponent(lemmaId)}`, { timeoutMs: READ_TIMEOUT_MS }),
    refetchInterval: lemmaActive ? POLL_MS : false,
    refetchIntervalInBackground: true,
    refetchOnWindowFocus: 'always'
  })

  useEffect(() => {
    setCheckResult(null)
  }, [lemmaId])

  const checkMut = useMutation({
    mutationFn: () => rest(`/lemmas/${encodeURIComponent(lemmaId)}/check`, { method: 'POST', timeoutMs: 45_000 }),
    onSuccess: data => {
      setCheckResult(data.check)
      qc.invalidateQueries({ queryKey: [ID, 'lemma', lemmaId] })
    },
    onError: err => {
      host.notifyError(err, t('checkFailed'))
    }
  })

  if (!lemmaId) {
    return jsx(EmptyState, {
      title: 'Select a lemma',
      description: 'Pick a node in the proof graph or lemma table to inspect its code, axioms, and failed attempts.'
    })
  }
  if (lemmaQuery.isLoading) {
    return jsxs('div', {
      className: 'flex items-center gap-2 p-4 text-xs text-(--ui-text-tertiary)',
      children: [jsx(GlyphSpinner, {}), jsx('span', { children: 'Loading lemma…' })]
    })
  }
  if (lemmaQuery.isError) {
    return jsx(ErrorState, {
      title: 'Failed to load lemma',
      description: lemmaQuery.error?.message || 'Could not load lemma details.'
    })
  }

  const lemma = lemmaQuery.data?.lemma
  if (!lemma) return null
  const meta = statusMeta(lemma.status)

  const sendToChat = () => {
    const prompt = `Load ONLY skill "proof-finder:proof-worker" and work on lemma "${lemma.name}" in proof project "${project.id}". Check proof_status first, use ONLY proof_* / lean_* tools for Lean work, and avoid repeating recorded dead ends.`
    void launchChat({
      prompt,
      title: `Lemma: ${lemma.name.split('.').slice(-1)[0]}`,
      modelOverride,
      autoSend: true,
      onQueued: () => host.notify({ kind: 'info', message: t('sentToChat', lemma.name) })
    })
  }

  return jsxs('div', {
    className: 'flex flex-col gap-3',
    children: [
      jsxs('div', {
        className: 'flex flex-wrap items-start justify-between gap-2 border-b border-(--ui-stroke-secondary) pb-2.5',
        children: [
          jsxs('div', {
            className: 'min-w-0',
            children: [
              jsxs('div', {
                className: 'flex items-center gap-2',
                children: [
                  jsx('span', { className: 'truncate font-mono text-sm font-semibold text-(--ui-text-primary)', children: lemma.name }),
                  jsx(Badge, { variant: meta.variant, size: 'xs', children: meta.label })
                ]
              }),
              jsx('div', {
                className: 'mt-0.5 font-mono text-xs text-(--ui-text-tertiary)',
                children: lemma.is_root ? `${lemma.module_path} · Root` : lemma.module_path
              })
            ]
          }),
          jsxs('div', {
            className: 'flex flex-wrap items-center gap-1',
            children: [
              jsx(Tip, {
                label: campaignRunning
                  ? 'Optional manual check while workers run Lean automatically'
                  : 'Run a one-off Lean LSP check on this file',
                children: jsx(Button, {
                  size: 'xs',
                  variant: 'ghost',
                  disabled: checkMut.isPending,
                  onClick: () => checkMut.mutate(),
                  children: checkMut.isPending ? 'Checking…' : 'Check in Lean'
                })
              }),
              jsx(Tip, {
                label: campaignRunning
                  ? 'Open a separate manual chat on this lemma'
                  : 'Work on this lemma interactively in chat',
                children: jsx(Button, {
                  size: 'xs',
                  variant: campaignRunning || lemma.status === 'proved' || lemma.status === 'verified' ? 'ghost' : 'secondary',
                  onClick: sendToChat,
                  children: 'Work in chat'
                })
              }),
              lemma.assigned_worker && host.openSession
                ? jsx(Button, {
                    size: 'xs',
                    variant: 'ghost',
                    onClick: () => host.openSession(lemma.assigned_worker),
                    children: 'Worker chat'
                  })
                : null
            ]
          })
        ]
      }),

      campaignRunning
        ? jsxs('div', {
            className: 'flex items-center gap-2 text-xs text-(--ui-text-secondary)',
            children: [
              jsx(ColorDot, { tone: 'good', size: 6 }),
              jsx('span', {
                children: 'Autonomous workers are checking and submitting proofs automatically.'
              })
            ]
          })
        : null,

      checkResult
        ? jsxs('div', {
            className: 'rounded-md border border-(--ui-stroke-secondary) bg-(--ui-bg-secondary) p-2 text-xs',
            children: [
              jsxs('div', {
                className: 'flex items-center justify-between gap-2',
                children: [
                  jsxs('span', {
                    className: 'font-medium text-(--ui-text-primary)',
                    children: [
                      checkResult.ok
                        ? 'Clean (0 errors, 0 sorry)'
                        : `${checkResult.error_count} error(s), ${checkResult.sorry_count} sorry`
                    ]
                  }),
                  jsx('span', {
                    className: 'text-(--ui-text-tertiary)',
                    children: formatDurationMs(checkResult.elapsed_ms)
                  })
                ]
              }),
              (checkResult.diagnostics || []).slice(0, 5).map((d, i) =>
                jsx(
                  'div',
                  {
                    className: 'mt-1 font-mono text-[0.7rem] text-(--ui-text-secondary)',
                    children: `L${d.line}:${d.col} [${d.severity_name}] ${d.message}`
                  },
                  i
                )
              )
            ]
          })
        : null,

      (() => {
        const docSummary = extractLeanDocComment(lemma.code)
        const { imports, body } = splitLeanImports(lemma.code)
        const isClosed = lemma.status === 'proved' || lemma.status === 'verified'
        return jsxs('div', {
          className: 'flex flex-col gap-3',
          children: [
            docSummary
              ? jsx('p', {
                  className: 'text-[13px] leading-relaxed text-(--ui-text-primary)',
                  children: docSummary
                })
              : null,

            jsxs('div', {
              className: 'flex flex-col gap-1.5',
              children: [
                jsx('div', { className: 'text-xs font-medium text-(--ui-text-secondary)', children: 'Statement' }),
                jsx('pre', {
                  className: 'overflow-x-auto rounded-md bg-(--ui-bg-secondary)/60 px-3 py-2 font-mono text-xs text-(--ui-text-primary)',
                  children: lemma.statement
                })
              ]
            }),

            isClosed && lemma.axioms && lemma.axioms.length > 0
              ? jsxs('div', {
                  className: 'flex flex-wrap items-center gap-1.5 text-xs text-(--ui-text-secondary)',
                  children: [
                    jsx(ColorDot, { tone: 'good', size: 7 }),
                    jsx('span', { className: 'font-medium text-(--ui-text-primary)', children: 'Standard axioms only' }),
                    jsx('span', { className: 'text-(--ui-text-tertiary)', children: '·' }),
                    jsx('span', { className: 'font-mono text-(--ui-text-secondary)', children: lemma.axioms.join(', ') })
                  ]
                })
              : null,

            lemma.code
              ? jsxs('div', {
                  className: 'flex flex-col gap-1.5 border-t border-(--ui-stroke-secondary)/60 pt-3',
                  children: [
                    jsxs('div', {
                      className: 'flex items-center justify-between gap-2',
                      children: [
                        jsxs('div', {
                          className: 'flex items-center gap-2',
                          children: [
                            jsx('span', { className: 'text-xs font-medium text-(--ui-text-secondary)', children: 'Lean proof' }),
                            imports.length > 0
                              ? jsx(Button, {
                                  size: 'xs',
                                  variant: 'ghost',
                                  onClick: () => setShowImports(v => !v),
                                  children: showImports ? `Hide imports (${imports.length})` : `Imports (${imports.length})`
                                })
                              : null
                          ]
                        }),
                        jsx(CopyButton, { text: lemma.code, label: 'Copy' })
                      ]
                    }),
                    showImports && imports.length > 0
                      ? jsx('pre', {
                          className: 'overflow-x-auto rounded bg-(--ui-bg-secondary)/40 px-2.5 py-1.5 font-mono text-xs text-(--ui-text-tertiary)',
                          children: imports.join('\n')
                        })
                      : null,
                    jsx('pre', {
                      className: 'max-h-72 overflow-auto rounded-md bg-(--ui-bg-secondary)/60 px-3 py-2.5 font-mono text-xs leading-relaxed text-(--ui-text-primary)',
                      children: body
                    })
                  ]
                })
              : null
          ]
        })
      })(),

      jsxs('div', {
        className: 'flex flex-col gap-1.5 border-t border-(--ui-stroke-secondary)/60 pt-3',
        children: [
          jsxs('div', {
            className: 'flex items-center justify-between',
            children: [
              jsx('span', { className: 'text-xs font-medium text-(--ui-text-secondary)', children: 'Attempt ledger' }),
              jsx('span', { className: 'text-xs tabular-nums text-(--ui-text-tertiary)', children: `${(lemma.attempts || []).length} recorded` })
            ]
          }),
          (lemma.attempts || []).length === 0
            ? jsx('div', {
                className: 'py-2 text-xs text-(--ui-text-tertiary)',
                children: 'No attempts recorded yet.'
              })
            : jsx('div', {
                className: 'flex flex-col divide-y divide-(--ui-stroke-secondary)/50',
                children: lemma.attempts.map(att => {
                  const am = statusMeta(att.outcome)
                  return jsxs(
                    'div',
                    {
                      className: 'py-2 text-xs',
                      children: [
                        jsxs('div', {
                          className: 'flex items-center justify-between gap-2',
                          children: [
                            jsxs('div', {
                              className: 'flex items-center gap-1.5',
                              children: [
                                jsx(Badge, { variant: am.variant, size: 'xs', children: am.label }),
                                jsx('span', { className: 'font-medium text-(--ui-text-primary)', children: att.strategy })
                              ]
                            }),
                            jsx('span', {
                              className: 'shrink-0 text-[0.68rem] text-(--ui-text-tertiary)',
                              children: `${formatDurationMs(att.duration_ms)} · ${formatEpochAgo(att.created_at)}`
                            })
                          ]
                        }),
                        att.lesson
                          ? jsx('div', {
                              className: 'mt-1 whitespace-pre-wrap text-[0.72rem] text-(--ui-text-secondary)',
                              children: att.lesson
                            })
                          : null,
                        att.sorry_count > 0 || att.error_count > 0
                          ? jsx('div', {
                              className: 'mt-1 text-[0.68rem] text-(--ui-text-tertiary)',
                              children: `errors: ${att.error_count} · sorry: ${att.sorry_count}`
                            })
                          : null
                      ]
                    },
                    att.id
                  )
                })
              })
        ]
      })
    ]
  })
}

function VerifiedCertificateCard({ project, onRunParanoid, comparatorRunning }) {
  const lv = project?.latest_verification
  const kernels = lv?.kernels?.length ? lv.kernels : ['Lean 4', 'nanoda']
  const summaryMd = useMemo(() => buildProofSummaryMarkdown(project), [project])
  const rootLemma = (project?.lemmas || []).find(l => l.is_root) || (project?.lemmas || [])[0]
  const axioms = rootLemma?.axioms?.length ? rootLemma.axioms : ['propext', 'Quot.sound', 'Classical.choice']
  const usage = project?.campaign?.usage

  return jsxs('div', {
    className: 'relative overflow-hidden rounded-lg border border-(--ui-stroke-secondary) px-5 py-4 text-xs',
    style: {
      background:
        'radial-gradient(60% 140% at 0% 0%, color-mix(in srgb, var(--ui-green) 14%, transparent), transparent 72%), color-mix(in srgb, var(--ui-bg-secondary) 72%, var(--ui-bg-primary))'
    },
    children: [
      jsxs('div', {
        className: 'flex flex-wrap items-center justify-between gap-4',
        children: [
          jsxs('div', {
            className: 'flex min-w-0 items-center gap-3.5',
            children: [
              jsx('div', {
                className: 'flex h-10 w-10 shrink-0 items-center justify-center rounded-md border',
                style: {
                  borderColor: 'color-mix(in srgb, var(--ui-green) 45%, transparent)',
                  backgroundColor: 'color-mix(in srgb, var(--ui-green) 12%, transparent)',
                  color: 'var(--ui-green)'
                },
                'aria-hidden': 'true',
                children: jsxs('svg', {
                  width: 20,
                  height: 20,
                  viewBox: '0 0 20 20',
                  fill: 'none',
                  children: [
                    jsx('rect', { x: 2.5, y: 2.5, width: 15, height: 15, rx: 2.5, stroke: 'currentColor', strokeWidth: 1.4, opacity: 0.45 }),
                    jsx('rect', { x: 6.5, y: 6.5, width: 7, height: 7, rx: 1, fill: 'currentColor' })
                  ]
                })
              }),
              jsxs('div', {
                className: 'min-w-0',
                children: [
                  jsxs('div', {
                    className: 'flex flex-wrap items-baseline gap-2.5',
                    children: [
                      jsx('span', {
                        className: 'text-[15px] font-semibold tracking-tight text-(--ui-text-primary)',
                        children: 'Proof verified'
                      }),
                      jsx('span', {
                        className: 'font-mono text-xs text-(--ui-text-tertiary)',
                        children: `Q.E.D. · ${(project.challenge_sha256 || '').slice(0, 12)}`
                      })
                    ]
                  }),
                  jsx('div', {
                    className: 'mt-1 text-xs leading-relaxed text-(--ui-text-secondary)',
                    children: `Checked independently by ${kernels.join(' and ')} against Challenge.lean with standard axioms only (${axioms.join(', ')}).`
                  }),
                  jsxs('div', {
                    className: 'mt-2 flex flex-wrap items-center gap-x-4 gap-y-1 text-xs tabular-nums text-(--ui-text-tertiary)',
                    children: [
                      jsx('span', {
                        children: `${project.lemma_counts.closed}/${project.lemma_counts.total} lemmas closed`
                      }),
                      usage && usage.total_cost_usd > 0
                        ? jsx('span', {
                            children: `${formatUsd(usage.total_cost_usd)} · ${formatTokens(usage.total_tokens)}`
                          })
                        : null,
                      lv?.mode
                        ? jsx('span', {
                            children: `Comparator mode: ${lv.mode}`
                          })
                        : null
                    ]
                  })
                ]
              })
            ]
          }),
          jsxs('div', {
            className: 'flex shrink-0 flex-wrap items-center gap-1.5',
            children: [
              jsx(CopyButton, { text: summaryMd, label: 'Copy summary' }),
              lv?.mode !== 'paranoid' && onRunParanoid
                ? jsx(Button, {
                    size: 'xs',
                    variant: 'ghost',
                    disabled: comparatorRunning,
                    onClick: onRunParanoid,
                    children: comparatorRunning ? 'Verifying…' : 'Paranoid check'
                  })
                : null,
              jsx(Button, {
                size: 'sm',
                variant: 'secondary',
                onClick: () => downloadLeanBundle(project),
                children: 'Download .lean bundle'
              })
            ]
          })
        ]
      })
    ]
  })
}

function CampaignControlStrip({ project, selectedLemma, modelOverride, rest, onRunParanoid, comparatorRunning = false }) {
  const qc = useQueryClient()
  const camp = project?.campaign || null
  const [maxRounds, setMaxRounds] = useState(() => camp?.max_rounds || 5)
  const [workersPerRound, setWorkersPerRound] = useState(() => camp?.workers_per_round || 3)
  const [maxCostUsd, setMaxCostUsd] = useState(() => Number(camp?.max_cost_usd || 0))
  const [plateauRounds, setPlateauRounds] = useState(() => (camp?.plateau_rounds ?? 2))
  const [blindMode, setBlindMode] = useState(() => Boolean(camp?.blind))
  const [falsificationTrack, setFalsificationTrack] = useState(() => (camp?.falsification_track ?? true))
  const [phaseMode, setPhaseMode] = useState(() => camp?.phase || 'research')
  const [refereeOverride, setRefereeOverride] = useState(() =>
    camp?.referee_model
      ? { model: camp.referee_model, provider: camp.referee_provider || '', effort: camp.referee_effort || '' }
      : { model: '', provider: '', effort: '' }
  )
  const [showHintBox, setShowHintBox] = useState(false)
  const [hintText, setHintText] = useState('')

  useEffect(() => {
    if (camp?.workers_per_round) setWorkersPerRound(camp.workers_per_round)
    if (camp?.max_rounds) setMaxRounds(camp.max_rounds)
    if (camp && camp.max_cost_usd !== undefined) setMaxCostUsd(Number(camp.max_cost_usd || 0))
    if (camp && camp.plateau_rounds !== undefined) setPlateauRounds(Number(camp.plateau_rounds))
    if (camp && camp.blind !== undefined) setBlindMode(Boolean(camp.blind))
    if (camp && camp.falsification_track !== undefined) setFalsificationTrack(Boolean(camp.falsification_track))
    if (camp?.phase) setPhaseMode(camp.phase)
    if (camp && camp.referee_model !== undefined) {
      setRefereeOverride({
        model: camp.referee_model || '',
        provider: camp.referee_provider || '',
        effort: camp.referee_effort || ''
      })
    }
  }, [
    camp?.id,
    camp?.workers_per_round,
    camp?.max_rounds,
    camp?.max_cost_usd,
    camp?.plateau_rounds,
    camp?.blind,
    camp?.falsification_track,
    camp?.phase,
    camp?.referee_model,
    camp?.referee_provider,
    camp?.referee_effort
  ])

  const isRunning = camp?.status === 'running'
  const isVerified = project?.status === 'verified' || camp?.status === 'verified'
  const counts = project?.lemma_counts || { closed: 0, total: 0 }
  const openCount = Math.max(0, (counts.total || 0) - (counts.closed || 0))
  const live = camp?.live || null
  const usage = camp?.usage || null
  const openLeaves = useMemo(
    () =>
      (project?.lemmas || []).filter(
        l => l.status !== 'proved' && l.status !== 'verified' && l.status !== 'disproved' && !l.is_root
      ),
    [project?.lemmas]
  )

  const invalidate = () => qc.invalidateQueries({ queryKey: [ID] })

  const configMut = useMutation({
    mutationFn: body =>
      rest(`/projects/${encodeURIComponent(project.id)}/campaign/config`, {
        method: 'PATCH',
        body,
        timeoutMs: 15_000
      }),
    onSuccess: data => {
      const c = data?.campaign
      host.notify({
        kind: 'success',
        message: `Updated live config: ${c?.workers_per_round || workersPerRound} workers/round, max ${c?.max_rounds || maxRounds} rounds.`
      })
      invalidate()
    },
    onError: err => host.notifyError(err, 'Could not update campaign config (restart gateway once if on older backend).')
  })

  const spawnWorkerMut = useMutation({
    mutationFn: () => {
      const target =
        selectedLemma &&
        selectedLemma.status !== 'proved' &&
        selectedLemma.status !== 'verified' &&
        !selectedLemma.is_root
          ? selectedLemma.name
          : openLeaves[openLeaves.length - 1]?.name || ''
      return rest(`/projects/${encodeURIComponent(project.id)}/campaign/spawn-worker`, {
        method: 'POST',
        body: { target_lemma: target },
        timeoutMs: 25_000
      })
    },
    onSuccess: data => {
      host.notify({
        kind: 'success',
        message: `Spawned extra parallel worker on ${data?.lemma || 'open leaf'} (${data?.task_id || 'queued'}).`
      })
      invalidate()
    },
    onError: err => host.notifyError(err, 'Could not spawn extra worker (restart gateway once if on older backend).')
  })

  const startMut = useMutation({
    mutationFn: () =>
      rest(`/projects/${encodeURIComponent(project.id)}/campaign/start`, {
        method: 'POST',
        body: {
          max_rounds: maxRounds,
          workers_per_round: workersPerRound,
          max_cost_usd: maxCostUsd,
          plateau_rounds: plateauRounds,
          model_override: modelOverride?.model || '',
          provider_override: modelOverride?.provider || '',
          reasoning_effort: modelOverride?.effort || '',
          phase: phaseMode,
          referee_model: refereeOverride?.model || '',
          referee_provider: refereeOverride?.provider || '',
          referee_effort: refereeOverride?.effort || '',
          blind: blindMode,
          falsification_track: falsificationTrack,
          hint: hintText.trim()
        },
        timeoutMs: 30_000
      }),
    onSuccess: () => {
      setHintText('')
      setShowHintBox(false)
      host.notify({ kind: 'success', message: `Autonomous Kanban campaign launched (${maxRounds} rounds).` })
      invalidate()
    },
    onError: err => host.notifyError(err, 'Could not launch campaign.')
  })

  const continueMut = useMutation({
    mutationFn: () =>
      rest(`/projects/${encodeURIComponent(project.id)}/campaign/continue`, {
        method: 'POST',
        body: {
          add_rounds: maxRounds,
          workers_per_round: workersPerRound,
          max_cost_usd: maxCostUsd,
          plateau_rounds: plateauRounds,
          model_override: modelOverride?.model || undefined,
          provider_override: modelOverride?.provider || undefined,
          reasoning_effort: modelOverride?.effort || undefined,
          phase: phaseMode,
          referee_model: refereeOverride?.model || '',
          referee_provider: refereeOverride?.provider || '',
          referee_effort: refereeOverride?.effort || '',
          hint: hintText.trim()
        },
        timeoutMs: 30_000
      }),
    onSuccess: () => {
      setHintText('')
      setShowHintBox(false)
      host.notify({ kind: 'success', message: `Queued next round (+${maxRounds} rounds budget).` })
      invalidate()
    },
    onError: err => host.notifyError(err, 'Could not continue campaign.')
  })

  const pauseMut = useMutation({
    mutationFn: () =>
      rest(`/projects/${encodeURIComponent(project.id)}/campaign/pause`, {
        method: 'POST',
        timeoutMs: 30_000
      }),
    onSuccess: () => {
      host.notify({ kind: 'info', message: 'Campaign paused and active Kanban worker stopped.' })
      invalidate()
    },
    onError: err => host.notifyError(err, 'Could not pause campaign.')
  })

  const hintMut = useMutation({
    mutationFn: text =>
      rest(`/projects/${encodeURIComponent(project.id)}/campaign/hint`, {
        method: 'POST',
        body: { hint: text },
        timeoutMs: 15_000
      }),
    onSuccess: () => {
      setHintText('')
      setShowHintBox(false)
      host.notify({ kind: 'success', message: 'Steering hint saved for this campaign.' })
      invalidate()
    },
    onError: err => host.notifyError(err, 'Could not save hint.')
  })

  const removeHintMut = useMutation({
    mutationFn: index => {
      const qs = index === null || index === undefined ? '' : `?index=${encodeURIComponent(String(index))}`
      return rest(`/projects/${encodeURIComponent(project.id)}/campaign/hint${qs}`, {
        method: 'DELETE',
        timeoutMs: 15_000
      })
    },
    onSuccess: (_data, index) => {
      host.notify({
        kind: 'info',
        message: index === null || index === undefined ? 'Cleared all guidance.' : 'Guidance removed.'
      })
      invalidate()
    },
    onError: err => host.notifyError(err, 'Could not remove guidance.')
  })

  const activity = camp?.activity || null
  const workerStatusLine = useMemo(() => {
    if (!camp) return `${counts.closed}/${counts.total} lemmas proved · click Launch campaign to prove autonomously`
    const modelTag = camp.model_override ? ` · ${camp.model_override}` : ''
    if (isVerified) return `All ${counts.total} lemmas verified by lake comparator${modelTag}`
    if (isRunning) {
      if (activity?.current_summary) {
        const ago = activity.last_activity_at ? ` · updated ${formatEpochAgo(activity.last_activity_at)}` : ''
        return `Round ${camp.current_round}/${camp.max_rounds}${modelTag} · ${activity.current_summary}${ago}`
      }
      const liveState =
        live?.status === 'running'
          ? `Worker running${live.started_at ? ` · started ${formatEpochAgo(live.started_at)}` : ''}`
          : 'Queued on Kanban (starting…)'
      return `Round ${camp.current_round}/${camp.max_rounds}${modelTag} · ${liveState}`
    }
    return `Stopped after Round ${camp.current_round}/${camp.max_rounds} · ${counts.closed}/${counts.total} lemmas proved (${openCount} remaining)${modelTag}`
  }, [activity, camp, counts.closed, counts.total, isRunning, isVerified, live, openCount])

  const busy = startMut.isPending || continueMut.isPending || pauseMut.isPending

  if (isVerified) {
    return jsx(VerifiedCertificateCard, { project, onRunParanoid, comparatorRunning })
  }

  return jsxs('div', {
    className: 'flex flex-col gap-2 rounded-md border border-(--ui-stroke-secondary) bg-(--ui-bg-secondary)/60 px-3 py-2.5 text-xs',
    children: [
      jsxs('div', {
        className: 'flex flex-wrap items-center justify-between gap-2',
        children: [
          jsxs('div', {
            className: 'flex min-w-0 items-center gap-2.5',
            children: [
              isRunning
                ? jsx(GlyphSpinner, {})
                : jsx(ColorDot, { tone: camp?.status === 'error' ? 'bad' : 'warn', size: 9 }),
              jsxs('div', {
                className: 'min-w-0',
                children: [
                  jsxs('div', {
                    className: 'flex flex-wrap items-center gap-2',
                    children: [
                      jsx('span', {
                        className: 'font-semibold text-(--ui-text-primary)',
                        children: isRunning
                          ? camp.phase === 'research'
                            ? String(live?.title || '').startsWith('[Referee]')
                              ? `Phase A · Adversarial referee · Round ${camp.current_round} of ${camp.max_rounds}`
                              : String(live?.title || '').startsWith('[Challenger]')
                                ? `Phase A · Cross-model challenger · Round ${camp.current_round} of ${camp.max_rounds}`
                                : `Phase A · Researching proof · Round ${camp.current_round} of ${camp.max_rounds}`
                            : camp.phase === 'formalize'
                              ? `Phase B · Formalizing blueprint · Round ${camp.current_round} of ${camp.max_rounds}`
                              : `Proving autonomously · Round ${camp.current_round} of ${camp.max_rounds}`
                          : camp
                            ? `Campaign ${camp.status}`
                            : 'Ready to prove autonomously'
                      }),
                      isRunning && (live?.started_at || camp?.updated_at)
                        ? jsx(LiveElapsedClock, { startedAt: live?.started_at || camp?.created_at })
                        : null,
                      usage && (usage.total_cost_usd > 0 || usage.total_tokens > 0)
                        ? jsx(Tip, {
                            label: `${usage.session_count || 0} agent sessions · ${formatTokens(usage.input_tokens)} in / ${formatTokens(usage.output_tokens)} out`,
                            children:
                              maxCostUsd > 0 && usage.total_cost_usd >= maxCostUsd * 0.85
                                ? jsx(Badge, {
                                    variant: 'warn',
                                    size: 'xs',
                                    children: `${formatUsd(usage.total_cost_usd)} / $${maxCostUsd} · ${formatTokens(usage.total_tokens)}`
                                  })
                                : jsx('span', {
                                    className: 'text-xs tabular-nums text-(--ui-text-secondary)',
                                    children: `${formatUsd(usage.total_cost_usd)}${maxCostUsd > 0 ? ` / $${maxCostUsd}` : ''} · ${formatTokens(usage.total_tokens)}`
                                  })
                          })
                        : null,
                      isRunning && activity?.active_workers > 0
                        ? jsx('span', {
                            className: 'text-xs tabular-nums text-(--ui-text-secondary)',
                            children: `${activity.active_workers} active ${activity.active_workers === 1 ? 'worker' : 'workers'}`
                          })
                        : null,
                      camp?.frontier_stall_streak > 0 && !isVerified
                        ? jsx(Tip, {
                            label:
                              'Consecutive rounds where the open leaf frontier did not close or narrow. Blueprint-First / Falsification-First mode activates at 2+ stalled rounds.',
                            children: jsx(Badge, {
                              variant: 'warn',
                              size: 'xs',
                              children: `Frontier stall ${camp.frontier_stall_streak}${plateauRounds > 0 ? `/${plateauRounds}` : ''}`
                            })
                          })
                        : null,
                      camp?.blind
                        ? jsx('span', { className: 'text-xs font-medium text-(--ui-accent-primary)', children: 'Blind' })
                        : null
                    ]
                  }),
                  jsx('div', {
                    className: 'mt-0.5 text-[0.72rem] text-(--ui-text-secondary)',
                    children: workerStatusLine
                  })
                ]
              })
            ]
          }),

          jsxs('div', {
            className: 'flex flex-wrap items-center gap-1.5',
            children: [
              !isVerified
                ? jsxs('div', {
                    className: 'flex items-center gap-1.5 text-[0.7rem] text-(--ui-text-tertiary)',
                    children: [
                      jsx(Tip, {
                        label: 'Parallel cloud-model workers per round (up to 10). Changes apply live to the next wave & round.',
                        children: jsxs('label', {
                          className: 'inline-flex items-center gap-1',
                          children: [
                            jsx('span', { children: 'Workers' }),
                            jsx('select', {
                              value: workersPerRound,
                              disabled: configMut.isPending,
                              onChange: e => {
                                const val = Number(e.target.value)
                                setWorkersPerRound(val)
                                if (camp) configMut.mutate({ workers_per_round: val })
                              },
                              'aria-label': 'Workers per round',
                              className: 'h-7 rounded border border-(--ui-stroke-secondary) bg-(--ui-bg-primary) px-1.5 text-xs text-(--ui-text-primary)',
                              children: [1, 2, 3, 4, 6, 8, 10].map(n => jsx('option', { value: n, children: String(n) }, n))
                            })
                          ]
                        })
                      }),
                      jsx(Tip, {
                        label: 'Total round budget for this campaign. Increase live anytime without pausing.',
                        children: jsxs('label', {
                          className: 'inline-flex items-center gap-1',
                          children: [
                            jsx('span', { children: 'Rounds' }),
                            jsx('select', {
                              value: maxRounds,
                              disabled: configMut.isPending,
                              onChange: e => {
                                const val = Number(e.target.value)
                                setMaxRounds(val)
                                if (camp) configMut.mutate({ max_rounds: val })
                              },
                              'aria-label': 'Max rounds',
                              className: 'h-7 rounded border border-(--ui-stroke-secondary) bg-(--ui-bg-primary) px-1.5 text-xs text-(--ui-text-primary)',
                              children: [...new Set([3, 5, 10, 15, 20, 30, 50, 75, 100, maxRounds].filter(Boolean))].sort((a, b) => a - b).map(n =>
                                jsx('option', { value: n, children: String(n) }, n)
                              )
                            })
                          ]
                        })
                      }),
                      jsx(Tip, {
                        label: 'Auto-pause before the next round if cumulative campaign spend reaches this budget cap.',
                        children: jsxs('label', {
                          className: 'inline-flex items-center gap-1',
                          children: [
                            jsx('span', { children: 'Cap' }),
                            jsx('select', {
                              value: maxCostUsd,
                              disabled: configMut.isPending,
                              onChange: e => {
                                const val = Number(e.target.value)
                                setMaxCostUsd(val)
                                if (camp) configMut.mutate({ max_cost_usd: val })
                              },
                              'aria-label': 'Spend cap USD',
                              className: 'h-7 rounded border border-(--ui-stroke-secondary) bg-(--ui-bg-primary) px-1.5 text-xs text-(--ui-text-primary)',
                              children: [...new Set([0, 10, 25, 50, 100, 200, 500, 1000, 2000, maxCostUsd])].sort((a, b) => a - b).map(n =>
                                jsx('option', { value: n, children: n === 0 ? 'Off' : `$${n}` }, n)
                              )
                            })
                          ]
                        })
                      }),
                      jsx(Tip, {
                        label: 'Auto-pause after N consecutive rounds where the open frontier leaves do not close or narrow (side lemmas alone do not reset this).',
                        children: jsxs('label', {
                          className: 'inline-flex items-center gap-1',
                          children: [
                            jsx('span', { children: 'Plateau' }),
                            jsx('select', {
                              value: plateauRounds,
                              disabled: configMut.isPending,
                              onChange: e => {
                                const val = Number(e.target.value)
                                setPlateauRounds(val)
                                if (camp) configMut.mutate({ plateau_rounds: val })
                              },
                              'aria-label': 'Plateau auto-pause rounds',
                              className: 'h-7 rounded border border-(--ui-stroke-secondary) bg-(--ui-bg-primary) px-1.5 text-xs text-(--ui-text-primary)',
                              children: [0, 1, 2, 3, 5].map(n =>
                                jsx('option', { value: n, children: n === 0 ? 'Off' : `${n} rd${n === 1 ? '' : 's'}` }, n)
                              )
                            })
                          ]
                        })
                      }),
                      jsx(Tip, {
                        label:
                          phaseMode === 'research'
                            ? 'Phase A (Research -> Lean): write and referee complete proof manuscripts with math_python first, then bulk-compile into Lean.'
                            : phaseMode === 'formalize'
                              ? 'Phase B (Bulk Formalize): compile the approved manuscript into a multi-layer Lean blueprint and prove layers in parallel.'
                              : 'Direct Lean: jump straight into Lean 4 lemmas without a Phase A manuscript.',
                        children: jsxs('label', {
                          className: 'inline-flex items-center gap-1',
                          children: [
                            jsx('span', { children: 'Mode' }),
                            jsx('select', {
                              value: phaseMode,
                              disabled: configMut.isPending,
                              onChange: e => {
                                const val = e.target.value
                                setPhaseMode(val)
                                if (camp) configMut.mutate({ phase: val })
                              },
                              'aria-label': 'Campaign phase mode',
                              className: 'h-7 rounded border border-(--ui-stroke-secondary) bg-(--ui-bg-primary) px-1.5 text-xs text-(--ui-text-primary)',
                              children: [
                                jsx('option', { value: 'research', children: 'Research → Lean' }, 'research'),
                                jsx('option', { value: 'formalize', children: 'Bulk formalize' }, 'formalize'),
                                jsx('option', { value: 'direct', children: 'Direct Lean' }, 'direct')
                              ]
                            })
                          ]
                        })
                      }),
                      jsx(Tip, {
                        label: blindMode
                          ? 'Blind mode ON (enforced): web_search, web_extract, and browser/network calls are hard-blocked for all workers on this campaign.'
                          : 'Blind mode OFF: workers may search mathematical literature. Click to hard-block web search and external lookups.',
                        children: jsx('button', {
                          type: 'button',
                          disabled: configMut.isPending,
                          onClick: () => {
                            const next = !blindMode
                            setBlindMode(next)
                            if (camp) configMut.mutate({ blind: next })
                          },
                          className: `h-7 rounded border px-2 text-xs font-medium transition-colors ${
                            blindMode
                              ? 'border-(--ui-accent-primary) bg-(--ui-accent-subtle) text-(--ui-accent-primary)'
                              : 'border-(--ui-stroke-secondary) bg-(--ui-bg-primary) text-(--ui-text-secondary) hover:text-(--ui-text-primary)'
                          }`,
                          children: blindMode ? 'Blind: On' : 'Blind: Off'
                        })
                      }),
                      jsx(Tip, {
                        label: falsificationTrack
                          ? 'Disproof track ON: dedicates 1 parallel Phase A worker as a structure-guided [Counterexample Hunter] that can submit a kernel-verified Lean 4 disproof via proof_submit_disproof.'
                          : 'Disproof track OFF: all Phase A workers pursue the locked Challenge.lean polarity only. Click to enable structure-guided counterexample hunting.',
                        children: jsx('button', {
                          type: 'button',
                          disabled: configMut.isPending,
                          onClick: () => {
                            const next = !falsificationTrack
                            setFalsificationTrack(next)
                            if (camp) configMut.mutate({ falsification_track: next })
                          },
                          className: `h-7 rounded border px-2 text-xs font-medium transition-colors ${
                            falsificationTrack
                              ? 'border-(--ui-accent-primary) bg-(--ui-accent-subtle) text-(--ui-accent-primary)'
                              : 'border-(--ui-stroke-secondary) bg-(--ui-bg-primary) text-(--ui-text-secondary) hover:text-(--ui-text-primary)'
                          }`,
                          children: falsificationTrack ? 'Disproof: On' : 'Disproof: Off'
                        })
                      })
                    ]
                  })
                : null,

              isRunning && openCount > 0
                ? jsx(Tip, {
                    label:
                      selectedLemma && selectedLemma.status !== 'proved' && selectedLemma.status !== 'verified' && !selectedLemma.is_root
                        ? `Immediately spin up an extra parallel cloud worker on ${selectedLemma.name}`
                        : 'Immediately spin up an extra parallel cloud worker on the deepest open leaf',
                    children: jsx(Button, {
                      size: 'xs',
                      variant: 'secondary',
                      disabled: spawnWorkerMut.isPending,
                      onClick: () => spawnWorkerMut.mutate(),
                      children: spawnWorkerMut.isPending ? 'Spawning…' : '+ Spawn worker'
                    })
                  })
                : null,

              !isVerified
                ? jsx(Tip, {
                    label: 'Optional: send a math trick, theorem idea, or leaf priority if you see the agents stuck on a dead end',
                    children: jsx(Button, {
                      size: 'xs',
                      variant: 'outline',
                      onClick: () => setShowHintBox(v => !v),
                      children: showHintBox ? 'Close steer' : 'Steer'
                    })
                  })
                : null,

              isRunning
                ? jsx(Button, {
                    size: 'xs',
                    variant: 'destructive',
                    disabled: busy,
                    onClick: () => pauseMut.mutate(),
                    children: pauseMut.isPending ? 'Pausing…' : 'Pause'
                  })
                : !isVerified
                  ? jsx(Button, {
                      size: 'xs',
                      variant: 'default',
                      disabled: busy,
                      onClick: () => (camp ? continueMut.mutate() : startMut.mutate()),
                      children: busy
                        ? 'Dispatching…'
                        : camp
                          ? `Run +${maxRounds} rounds`
                          : 'Launch campaign'
                    })
                  : null
            ]
          })
        ]
      }),

      !isVerified && phaseMode === 'research'
        ? jsxs('div', {
            className: 'flex flex-wrap items-center justify-between gap-2 border-t border-(--ui-stroke-secondary)/50 pt-2 text-xs',
            children: [
              jsxs('div', {
                className: 'flex flex-wrap items-center gap-2 text-(--ui-text-secondary)',
                children: [
                  jsx('span', { className: 'font-medium text-(--ui-text-primary)', children: 'Cross-model challenger & referee' }),
                  jsx('span', {
                    className: 'text-(--ui-text-tertiary)',
                    children: refereeOverride?.model
                      ? 'Alternates on open drafts and audits pending manuscripts'
                      : 'Optional: pick a second model family to challenge drafts and audit manuscripts'
                  })
                ]
              }),
              jsxs('div', {
                className: 'flex items-center gap-1.5',
                children: [
                  jsx(ModelPickerField, {
                    value: refereeOverride,
                    compact: true,
                    onChange: next => {
                      setRefereeOverride(next)
                      if (camp) {
                        configMut.mutate({
                          referee_model: next?.model || '',
                          referee_provider: next?.provider || '',
                          referee_effort: next?.effort || ''
                        })
                      }
                    }
                  }),
                  refereeOverride?.model
                    ? jsx(Button, {
                        size: 'xs',
                        variant: 'ghost',
                        onClick: () => {
                          const cleared = { model: '', provider: '', effort: '' }
                          setRefereeOverride(cleared)
                          if (camp) {
                            configMut.mutate({ referee_model: '', referee_provider: '', referee_effort: '' })
                          }
                        },
                        children: 'Clear'
                      })
                    : null
                ]
              })
            ]
          })
        : null,

      camp?.last_error && !isRunning
        ? jsxs('div', {
            className: 'flex items-center gap-2 rounded border border-(--ui-stroke-secondary) bg-(--ui-bg-primary)/70 px-2.5 py-1.5 text-[0.72rem] text-(--ui-text-primary)',
            style: { borderLeft: '3px solid var(--ui-yellow)' },
            children: [
              jsx(ColorDot, { tone: camp.status === 'error' ? 'bad' : 'warn', size: 7 }),
              jsx('span', { children: camp.last_error })
            ]
          })
        : null,

      showHintBox
        ? jsxs('div', {
            className: 'flex flex-col gap-2 border-t border-(--ui-stroke-secondary)/60 pt-2',
            children: [
              jsx('div', {
                className: 'text-[0.7rem] text-(--ui-text-tertiary)',
                children:
                  'Optional — use this when you spot a dead end or know a math trick / proof direction to suggest. Delivered to the active round and carried into subsequent rounds.'
              }),
              openLeaves.length > 0
                ? jsxs('div', {
                    className: 'flex flex-wrap items-center gap-1.5',
                    children: [
                      jsx('span', { className: 'text-[0.68rem] text-(--ui-text-tertiary)', children: 'Quick focus:' }),
                      openLeaves.slice(0, 4).map(l =>
                        jsx(
                          Button,
                          {
                            type: 'button',
                            size: 'xs',
                            variant: 'ghost',
                            onClick: () => setHintText(`Prioritize ${l.name} with a fresh algebraic decomposition instead of brute-force case splits.`),
                            children: l.name
                          },
                          l.id
                        )
                      )
                    ]
                  })
                : null,
              jsxs('form', {
                onSubmit: e => {
                  e.preventDefault()
                  if (!hintText.trim()) return
                  if (camp) {
                    hintMut.mutate(hintText.trim())
                  } else {
                    startMut.mutate()
                  }
                },
                className: 'flex flex-wrap items-center gap-2',
                children: [
                  jsx(Input, {
                    value: hintText,
                    onChange: e => setHintText(e.target.value),
                    placeholder: 'e.g. Try Turyn self-conjugacy mod 3, or split n = 36 by alternating parity first…',
                    className: 'h-7 min-w-0 flex-1 text-xs'
                  }),
                  jsx(Button, {
                    type: 'submit',
                    size: 'xs',
                    disabled: !hintText.trim() || hintMut.isPending || startMut.isPending,
                    children: camp ? (hintMut.isPending ? 'Sending…' : 'Send guidance') : 'Launch with guidance'
                  })
                ]
              })
            ]
          })
        : null,

      (camp?.user_hints || []).length > 0
        ? jsxs('div', {
            className: 'flex flex-wrap items-center gap-1.5 border-t border-(--ui-stroke-secondary)/40 pt-1.5 text-[0.68rem] text-(--ui-text-secondary)',
            children: [
              jsx('span', { className: 'text-(--ui-text-tertiary)', children: 'Active guidance:' }),
              (camp.user_hints || []).map((h, i) =>
                jsxs(
                  Badge,
                  {
                    variant: 'outline',
                    size: 'xs',
                    className: 'inline-flex items-center gap-1 pr-1',
                    title: h.text,
                    children: [
                      jsx('span', { children: h.text.length > 72 ? `${h.text.slice(0, 71)}…` : h.text }),
                      jsx('button', {
                        type: 'button',
                        disabled: removeHintMut.isPending,
                        onClick: () => removeHintMut.mutate(i),
                        'aria-label': 'Remove guidance',
                        title: 'Remove guidance',
                        className: 'ml-0.5 inline-flex h-3.5 w-3.5 items-center justify-center rounded-sm text-(--ui-text-tertiary) hover:bg-(--ui-bg-tertiary) hover:text-(--ui-text-primary) disabled:opacity-40',
                        children: '×'
                      })
                    ]
                  },
                  `${i}-${h.created_at || i}`
                )
              ),
              (camp.user_hints || []).length > 1
                ? jsx(Button, {
                    type: 'button',
                    size: 'xs',
                    variant: 'ghost',
                    disabled: removeHintMut.isPending,
                    onClick: () => removeHintMut.mutate(null),
                    className: 'h-5 px-1.5 text-[0.66rem] text-(--ui-text-tertiary)',
                    children: 'Clear all'
                  })
                : null
            ]
          })
        : null
    ]
  })
}

// Decode the base64 body of GET /paper/pdf/data into a PDF Blob, refusing anything
// that does not start with the PDF magic so a JSON error never renders as a document.
function pdfBlobFromBase64(b64) {
  if (typeof b64 !== 'string' || !b64) throw new Error('The server returned no PDF data.')
  let binary
  try {
    binary = atob(b64)
  } catch {
    throw new Error('The server returned malformed PDF data.')
  }
  if (!binary.startsWith('%PDF-')) throw new Error('The server did not return a PDF file.')
  const bytes = new Uint8Array(binary.length)
  for (let i = 0; i < binary.length; i += 1) bytes[i] = binary.charCodeAt(i)
  return new Blob([bytes], { type: 'application/pdf' })
}

// WebKit browsers (Safari, and every iOS browser) cannot show the inline PDF frame in the
// Webapp: a blob: document inherits the page's CSP (object-src 'none', strict script-src,
// frame-ancestors 'none'), and Safari's PDF viewer is plugin content that needs scripts, so
// the frame stays blank. Chromium (including Desktop's Electron) and Firefox render PDFs
// outside that policy. Those WebKit clients get Save PDF instead of a blank frame.
function pdfInlineUnsupported(userAgent) {
  const ua = String(userAgent ?? (typeof navigator !== 'undefined' ? navigator.userAgent : '') ?? '')
  if (/Electron\//.test(ua)) return false
  return /AppleWebKit\//.test(ua) && !/(Chrome|Chromium|Edg|OPR|Firefox)\//.test(ua)
}

function PaperPanel({ project, onRefresh, rest }) {
  const [subTab, setSubTab] = useState('report')
  const [notes, setNotes] = useState('')
  const [maxRevs, setMaxRevs] = useState(2)
  const [pdfOpen, setPdfOpen] = useState(false)
  const [pdfReload, setPdfReload] = useState(0)
  const [pdf, setPdf] = useState({ status: 'idle', url: '', filename: '', error: '' })
  const run = project?.paper_run || null
  const isActive = Boolean(run && ['authoring', 'refereeing', 'revising'].includes(run.status))
  // Identity of the run as the server last reported it (`updated_at` moves on every
  // update_paper_run), so a change here means the pipeline moved and artifacts are stale.
  const runKey = run ? `${run.id}:${run.status}:${run.revision_round}:${run.updated_at || ''}` : ''
  const artifactsKey = ['proof-finder', 'paper-artifacts', project.id]

  const artifactsQ = useQuery({
    queryKey: artifactsKey,
    queryFn: () => rest(`/projects/${encodeURIComponent(project.id)}/paper/artifacts`, { timeoutMs: 20_000 }),
    // Workers write paper.tex / paper.pdf only while the run is active, so poll only then.
    // Leaving an active state changes runKey (the project detail poll reconciles the run)
    // and emits a paper.* event; both refetch this query, so an idle run needs no timer.
    refetchInterval: isActive ? 5000 : false,
    refetchIntervalInBackground: true,
    refetchOnWindowFocus: 'always',
    refetchOnMount: 'always',
    staleTime: 2000
  })

  const artifacts = artifactsQ.data || null
  const hasPdf = Boolean(artifacts?.has_pdf)
  const pdfInline = !pdfInlineUnsupported()
  const pdfVersion = `${runKey}|${artifacts?.pdf_bytes || 0}`

  // Refetch when the run moves. Mount and project switches are skipped: refetchOnMount and
  // the new query key already fetch there, and invalidating would cancel that fetch and start
  // another (rest() cannot abort, so the server would still serve both).
  const lastRunRef = useRef({ projectId: project.id, runKey })
  useEffect(() => {
    const last = lastRunRef.current
    lastRunRef.current = { projectId: project.id, runKey }
    if (!runKey || last.projectId !== project.id || last.runKey === runKey) return
    queryClient.invalidateQueries({ queryKey: ['proof-finder', 'paper-artifacts', project.id] })
  }, [runKey, project.id])

  // The PDF comes through rest() as base64 and is shown from a blob: URL. rest() is the only
  // door that reaches the gateway with auth on every client: a plain href resolves against
  // Desktop's own file:// page (and Desktop denies every target=_blank), and a new Webapp tab
  // does not carry a session-token login. Re-read when the run moves or the PDF size changes.
  useEffect(() => {
    if (!pdfOpen || !hasPdf) {
      setPdf(prev => (prev.status === 'idle' && !prev.url && !prev.error ? prev : { status: 'idle', url: '', filename: '', error: '' }))
      return
    }
    let cancelled = false
    let objectUrl = ''
    setPdf({ status: 'loading', url: '', filename: '', error: '' })
    rest(`/projects/${encodeURIComponent(project.id)}/paper/pdf/data`, { timeoutMs: 60_000 })
      .then(data => {
        if (cancelled) return
        if (typeof URL === 'undefined' || typeof URL.createObjectURL !== 'function') {
          throw new Error('This client cannot display PDFs (no object URL support).')
        }
        objectUrl = URL.createObjectURL(pdfBlobFromBase64(data?.pdf_base64))
        setPdf({ status: 'ready', url: objectUrl, filename: data?.filename || `${project.id}-paper.pdf`, error: '' })
      })
      .catch(err => {
        if (!cancelled) setPdf({ status: 'error', url: '', filename: '', error: err?.message || String(err) })
      })
    return () => {
      cancelled = true
      if (objectUrl) URL.revokeObjectURL(objectUrl)
    }
  }, [pdfOpen, hasPdf, project.id, pdfVersion, pdfReload])

  const invalidateAll = () => {
    queryClient.invalidateQueries({ queryKey: artifactsKey })
    queryClient.invalidateQueries({ queryKey: ['proof-finder', 'project', project.id] })
    if (onRefresh) onRefresh()
  }

  const startMut = useMutation({
    mutationFn: ({ startWithReferee }) =>
      rest(`/projects/${encodeURIComponent(project.id)}/paper/start`, {
        method: 'POST',
        body: {
          start_with_referee: Boolean(startWithReferee),
          max_revisions: maxRevs,
          notes: notes.trim()
        },
        timeoutMs: 25_000
      }),
    onSuccess: (_data, vars) => {
      host.notify({
        kind: 'success',
        message: vars.startWithReferee ? 'Adversarial paper audit started.' : 'Paper authoring started.'
      })
      setNotes('')
      invalidateAll()
    },
    onError: err => host.notifyError(err, 'Could not start paper pipeline.')
  })

  const pauseMut = useMutation({
    mutationFn: () =>
      rest(`/projects/${encodeURIComponent(project.id)}/paper/pause`, {
        method: 'POST',
        timeoutMs: 15_000
      }),
    onSuccess: () => {
      host.notify({ kind: 'info', message: 'Paper pipeline paused.' })
      invalidateAll()
    },
    onError: err => host.notifyError(err, 'Could not pause paper pipeline.')
  })

  const continueMut = useMutation({
    mutationFn: () =>
      rest(`/projects/${encodeURIComponent(project.id)}/paper/continue`, {
        method: 'POST',
        body: { extra_revisions: 1, notes: notes.trim() },
        timeoutMs: 25_000
      }),
    onSuccess: () => {
      host.notify({ kind: 'success', message: 'Paper pipeline resumed.' })
      setNotes('')
      invalidateAll()
    },
    onError: err => host.notifyError(err, 'Could not continue paper pipeline.')
  })

  const statusMeta = st => {
    const map = {
      authoring: { label: 'Authoring draft', variant: 'warn' },
      refereeing: { label: 'Referee auditing', variant: 'warn' },
      revising: { label: 'Author revising', variant: 'warn' },
      approved: { label: 'Approved', variant: 'success' },
      needs_review: { label: 'Needs review', variant: 'destructive' },
      paused: { label: 'Paused', variant: 'secondary' },
      error: { label: 'Error', variant: 'destructive' }
    }
    return map[st] || { label: st || 'Not started', variant: 'outline' }
  }

  const meta = statusMeta(run?.status)
  const pdfKb = Math.max(1, Math.round((artifacts?.pdf_bytes || 0) / 1024))
  const blocking = run?.status === 'refereeing' ? [] : (artifacts?.referee_verdict?.blocking_issues || [])
  const canContinue = Boolean(run && ['needs_review', 'error', 'paused'].includes(run.status))
  const continueLabel = !run
    ? 'Continue'
    : run.status === 'needs_review'
      ? 'Continue (+1 rev)'
      : run.status === 'paused'
        ? 'Resume paper'
        : 'Retry step'

  return jsxs('div', {
    className: 'flex flex-col gap-3 rounded-md border border-(--ui-stroke-secondary) bg-(--ui-bg-secondary)/30 p-3 text-xs',
    children: [
      jsxs('div', {
        className: 'flex flex-wrap items-center justify-between gap-2',
        children: [
          jsxs('div', {
            className: 'flex flex-wrap items-center gap-2',
            children: [
              jsx('span', { className: 'font-semibold text-(--ui-text-primary)', children: 'Phase C · Adversarial Paper Pipeline' }),
              jsx(Badge, { variant: meta.variant, size: 'xs', children: meta.label }),
              run
                ? jsx('span', {
                    className: 'text-[0.7rem] text-(--ui-text-tertiary)',
                    children: `Revisions ${run.revision_round}/${run.max_revisions} · Author ${run.author_model || 'default'} ⇄ Referee ${run.referee_model || 'default'}`
                  })
                : null
            ]
          }),
          jsxs('div', {
            className: 'flex flex-wrap items-center gap-1.5',
            children: [
              hasPdf
                ? jsx(Button, {
                    size: 'xs',
                    variant: pdfOpen ? 'secondary' : 'outline',
                    'aria-expanded': pdfOpen,
                    onClick: () => setPdfOpen(open => !open),
                    children: pdfOpen ? 'Hide PDF' : `${pdfInline ? 'View PDF' : 'PDF'} (${pdfKb} KB)`
                  })
                : null,
              isActive
                ? jsx(Button, {
                    size: 'xs',
                    variant: 'outline',
                    disabled: pauseMut.isPending,
                    onClick: () => pauseMut.mutate(),
                    children: pauseMut.isPending ? 'Pausing…' : 'Pause'
                  })
                : jsxs('div', {
                    className: 'flex flex-wrap items-center gap-1.5',
                    children: [
                      jsx('select', {
                        value: maxRevs,
                        onChange: e => setMaxRevs(Number(e.target.value)),
                        'aria-label': 'Max paper revisions',
                        className: 'h-7 rounded border border-(--ui-stroke-secondary) bg-(--ui-bg-primary) px-1.5 text-xs text-(--ui-text-primary)',
                        children: [1, 2, 3, 4].map(n => jsx('option', { value: n, children: `${n} rev` }, n))
                      }),
                      canContinue
                        ? jsx(Button, {
                            size: 'xs',
                            variant: 'secondary',
                            disabled: continueMut.isPending,
                            onClick: () => continueMut.mutate(),
                            children: continueMut.isPending ? 'Resuming…' : continueLabel
                          })
                        : null,
                      artifacts?.has_tex
                        ? jsx(Button, {
                            size: 'xs',
                            variant: 'outline',
                            disabled: startMut.isPending,
                            onClick: () => startMut.mutate({ startWithReferee: true }),
                            children: startMut.isPending ? 'Starting…' : 'Audit draft'
                          })
                        : null,
                      jsx(Button, {
                        size: 'xs',
                        disabled: startMut.isPending,
                        onClick: () => startMut.mutate({ startWithReferee: false }),
                        children: startMut.isPending ? 'Starting…' : (artifacts?.has_tex ? 'Rewrite paper' : 'Write paper')
                      })
                    ]
                  })
            ]
          })
        ]
      }),

      pdfOpen && hasPdf
        ? jsxs('div', {
            className: 'flex flex-col gap-1.5 rounded border border-(--ui-stroke-secondary)/60 bg-(--ui-bg-primary) p-2',
            children: [
              jsxs('div', {
                className: 'flex flex-wrap items-center justify-between gap-2 text-[0.72rem] text-(--ui-text-secondary)',
                children: [
                  jsx('span', { className: 'truncate', children: pdf.filename || `${project.id}-paper.pdf` }),
                  pdf.status === 'ready'
                    ? jsx('a', {
                        href: pdf.url,
                        download: pdf.filename,
                        className: 'inline-flex h-7 items-center rounded border border-(--ui-stroke-secondary) bg-(--ui-bg-primary) px-2.5 text-xs font-medium text-(--ui-text-primary) hover:bg-(--ui-bg-tertiary)',
                        children: 'Save PDF'
                      })
                    : null
                ]
              }),
              pdf.status === 'ready' && pdfInline
                ? jsx('iframe', {
                    src: pdf.url,
                    title: `${project.id} paper PDF`,
                    className: 'w-full rounded border-0 bg-(--ui-bg-primary)',
                    style: { height: '70vh', minHeight: '20rem' }
                  })
                : pdf.status === 'ready'
                  ? jsx('div', {
                      className: 'rounded border border-(--ui-stroke-secondary)/60 bg-(--ui-bg-secondary)/40 px-2.5 py-2 text-[0.72rem] text-(--ui-text-secondary)',
                      children: 'This browser cannot show PDFs inside the Hermes webapp: its security policy blocks Safari’s PDF viewer. Use Save PDF and open the file in a PDF app.'
                    })
                : pdf.status === 'error'
                  ? jsxs('div', {
                      className: 'flex flex-wrap items-center justify-between gap-2 rounded border border-(--ui-danger)/40 bg-(--ui-danger)/10 px-2.5 py-2 text-[0.72rem] text-(--ui-text-primary)',
                      children: [
                        jsx('span', { children: `Could not load the PDF: ${pdf.error || 'unknown error'}` }),
                        jsx(Button, {
                          size: 'xs',
                          variant: 'outline',
                          onClick: () => setPdfReload(n => n + 1),
                          children: 'Retry'
                        })
                      ]
                    })
                  : jsxs('div', {
                      className: 'flex items-center gap-2 px-0.5 py-1 text-[0.72rem] text-(--ui-text-secondary)',
                      children: [jsx(GlyphSpinner, {}), jsx('span', { children: 'Loading PDF…' })]
                    })
            ]
          })
        : null,

      !isActive
        ? jsx(Input, {
            value: notes,
            onChange: e => setNotes(e.target.value),
            placeholder: 'Optional paper focus or referee instructions (e.g. emphasize flat-space symbol scope, verify all Table 3 bounds)…',
            className: 'h-7 text-xs'
          })
        : null,

      run?.last_error
        ? jsx('div', {
            className: 'rounded border border-(--ui-danger)/40 bg-(--ui-danger)/10 px-2.5 py-1.5 text-[0.72rem] text-(--ui-text-primary)',
            children: run.last_error
          })
        : null,

      run?.summary
        ? jsx('div', {
            className: 'rounded border border-(--ui-stroke-secondary)/70 bg-(--ui-bg-primary)/70 px-2.5 py-1.5 text-[0.74rem] text-(--ui-text-secondary)',
            children: run.summary
          })
        : null,

      blocking.length > 0
        ? jsxs('div', {
            className: 'rounded border border-(--ui-warn)/40 bg-(--ui-warn)/10 px-2.5 py-2 text-[0.72rem]',
            children: [
              jsx('div', { className: 'mb-1 font-medium text-(--ui-text-primary)', children: `Blocking referee items (${blocking.length})` }),
              jsx('ul', {
                className: 'list-disc space-y-0.5 pl-4 text-(--ui-text-secondary)',
                children: blocking.map((b, i) => jsx('li', { children: b }, i))
              })
            ]
          })
        : null,

      artifacts && (artifacts.referee_report || artifacts.paper_tex || artifacts.readme)
        ? jsxs('div', {
            className: 'flex flex-col gap-2',
            children: [
              jsxs('div', {
                className: 'flex items-center gap-1.5 border-b border-(--ui-stroke-secondary)/60 pb-1.5',
                children: [
                  ['report', 'Referee report'],
                  ['tex', 'LaTeX source'],
                  ['readme', 'README.md'],
                  ['revisions', 'Revision notes']
                ].map(([k, label]) =>
                  jsx(
                    Button,
                    {
                      size: 'xs',
                      variant: subTab === k ? 'secondary' : 'ghost',
                      onClick: () => setSubTab(k),
                      children: label
                    },
                    k
                  )
                )
              }),
              jsx('pre', {
                className: 'max-h-[420px] overflow-auto whitespace-pre-wrap rounded border border-(--ui-stroke-secondary)/60 bg-(--ui-bg-primary) p-2.5 font-mono text-[0.7rem] leading-relaxed text-(--ui-text-secondary)',
                children:
                  subTab === 'report'
                    ? (artifacts.referee_report || 'No referee report yet.')
                    : subTab === 'tex'
                      ? (artifacts.paper_tex || 'No paper.tex yet.')
                      : subTab === 'readme'
                        ? (artifacts.readme || 'No README.md yet.')
                        : (artifacts.revision_notes || 'No revision notes yet.')
              })
            ]
          })
        : artifactsQ.isLoading
          ? jsxs('div', {
              className: 'flex items-center gap-2 rounded border border-(--ui-stroke-secondary)/60 bg-(--ui-bg-primary) px-2.5 py-2 text-[0.72rem] text-(--ui-text-secondary)',
              children: [jsx(GlyphSpinner, {}), jsx('span', { children: 'Loading paper artifacts…' })]
            })
          : artifactsQ.isError
            ? jsxs('div', {
                className: 'flex flex-wrap items-center justify-between gap-2 rounded border border-(--ui-danger)/40 bg-(--ui-danger)/10 px-2.5 py-2 text-[0.72rem] text-(--ui-text-primary)',
                children: [
                  jsx('span', { children: `Could not load paper artifacts: ${artifactsQ.error?.message || 'unknown error'}` }),
                  jsx(Button, {
                    size: 'xs',
                    variant: 'outline',
                    onClick: () => artifactsQ.refetch(),
                    children: 'Retry'
                  })
                ]
              })
            : jsx(EmptyState, {
                title: 'No paper artifacts yet',
                description: 'Click Write paper on a verified proof to run the cross-model Author ⇄ Adversarial Referee ⇄ Revise LaTeX pipeline.'
              })
    ]
  })
}

function ManuscriptsPanel({ project }) {
  const manuscripts = project?.manuscripts || []
  const [selectedId, setSelectedId] = useState(() => manuscripts[0]?.id || null)

  useEffect(() => {
    if (!manuscripts.length) {
      setSelectedId(null)
    } else if (!manuscripts.some(m => m.id === selectedId)) {
      setSelectedId(manuscripts[0].id)
    }
  }, [manuscripts, selectedId])

  if (manuscripts.length === 0) {
    return jsx(EmptyState, {
      title: 'No research manuscripts yet',
      description: 'In Research -> Lean mode, parallel researchers write complete proof manuscripts here and an independent Adversarial Referee audits them before Lean formalization.'
    })
  }

  const active = manuscripts.find(m => m.id === selectedId) || manuscripts[0]
  const msVariant = st => {
    if (st === 'approved') return 'success'
    if (st === 'refuted') return 'destructive'
    if (st === 'needs_revision' || st === 'under_review') return 'warn'
    return 'secondary'
  }
  const msLabel = st => {
    const map = {
      drafting: 'Drafting',
      under_review: 'Under review',
      needs_revision: 'Needs revision',
      approved: 'Approved',
      refuted: 'Refuted',
      superseded: 'Superseded'
    }
    return map[st] || st
  }

  return jsxs('div', {
    className: 'flex flex-col divide-y divide-(--ui-stroke-secondary)/70 rounded-md border border-(--ui-stroke-secondary) bg-(--ui-bg-secondary)/30 text-xs',
    children: [
      jsx('div', {
        className: 'flex flex-wrap items-center gap-1.5 px-3 py-2',
        children: manuscripts.map(m =>
          jsx(
            Button,
            {
              size: 'xs',
              variant: m.id === active.id ? 'secondary' : 'ghost',
              onClick: () => setSelectedId(m.id),
              children: `#${m.id} v${m.version} · ${m.title.slice(0, 34)}`
            },
            m.id
          )
        )
      }),
      jsxs('div', {
        className: 'flex flex-col gap-3 px-3.5 py-3',
        children: [
          jsxs('div', {
            className: 'flex flex-wrap items-start justify-between gap-2',
            children: [
              jsxs('div', {
                className: 'min-w-0',
                children: [
                  jsxs('div', {
                    className: 'flex flex-wrap items-center gap-2',
                    children: [
                      jsx('span', { className: 'text-sm font-semibold text-(--ui-text-primary)', children: active.title }),
                      jsx(Badge, { variant: msVariant(active.status), size: 'xs', children: msLabel(active.status) }),
                      jsx('span', { className: 'tabular-nums text-(--ui-text-tertiary)', children: `v${active.version}` })
                    ]
                  }),
                  active.architecture
                    ? jsx('div', {
                        className: 'mt-0.5 text-(--ui-text-secondary)',
                        children: `Architecture: ${active.architecture}`
                      })
                    : null
                ]
              }),
              jsx(CopyButton, { text: active.body_markdown || '', label: 'Copy manuscript' })
            ]
          }),
          active.critical_bridge
            ? jsxs('div', {
                className: 'border-l-2 border-(--ui-accent-primary) pl-2.5 text-(--ui-text-secondary)',
                children: [
                  jsx('span', { className: 'font-medium text-(--ui-text-primary)', children: 'Critical bridge: ' }),
                  active.critical_bridge
                ]
              })
            : null,
          active.referee_report
            ? jsxs('div', {
                className: 'border-t border-(--ui-stroke-secondary)/60 pt-2.5',
                children: [
                  jsxs('div', {
                    className: 'mb-1 flex items-center justify-between text-(--ui-text-secondary)',
                    children: [
                      jsx('span', {
                        className: 'font-medium',
                        children: `Adversarial referee report${active.referee_model ? ` (${active.referee_model})` : ''}`
                      }),
                      jsx('span', { className: 'tabular-nums text-(--ui-text-tertiary)', children: formatEpochAgo(active.updated_at) })
                    ]
                  }),
                  jsx('pre', {
                    className: 'max-h-56 overflow-auto whitespace-pre-wrap rounded bg-(--ui-bg-primary) px-3 py-2 font-sans text-xs leading-relaxed text-(--ui-text-primary)',
                    children: active.referee_report
                  })
                ]
              })
            : null,
          jsxs('div', {
            className: 'border-t border-(--ui-stroke-secondary)/60 pt-2.5',
            children: [
              jsx('div', { className: 'mb-1 font-medium text-(--ui-text-secondary)', children: 'Proof manuscript' }),
              jsx('pre', {
                className: 'max-h-96 overflow-auto whitespace-pre-wrap rounded bg-(--ui-bg-primary) px-3 py-2.5 font-sans text-xs leading-relaxed text-(--ui-text-primary)',
                children: active.body_markdown
              })
            ]
          })
        ]
      })
    ]
  })
}


function LiveWorkersStrip({ activity, onSelectTarget }) {
  const workers = activity?.workers || []
  if (workers.length === 0) return null
  const activeCount = workers.filter(w => w.status === 'running').length

  return jsxs('div', {
    className: 'flex flex-col gap-1.5',
    children: [
      jsxs('div', {
        className: 'flex items-center justify-between text-xs text-(--ui-text-secondary)',
        children: [
          jsx('span', {
            className: 'font-medium tabular-nums',
            children:
              activeCount > 0
                ? `Active agents (${activeCount} of ${workers.length})`
                : `Agents (${workers.length} completed)`
          })
        ]
      }),
      jsx('div', {
        style: { display: 'grid', gridTemplateColumns: 'repeat(auto-fit, minmax(220px, 1fr))', gap: '8px' },
        children: workers.map(w => {
          const running = w.status === 'running'
          const accent = running ? 'var(--ui-yellow)' : w.proved_lemmas?.length ? 'var(--ui-green)' : 'var(--ui-stroke-secondary)'
          return jsxs(
            'div',
            {
              className: 'flex flex-col gap-1 rounded-md border border-(--ui-stroke-secondary) bg-(--ui-bg-secondary)/40 px-2.5 py-2 text-xs',
              style: { borderLeft: `3px solid ${accent}` },
              children: [
                jsxs('div', {
                  className: 'flex items-center justify-between gap-1.5',
                  children: [
                    jsxs('div', {
                      className: 'flex min-w-0 items-center gap-1.5',
                      children: [
                        running
                          ? jsx(GlyphSpinner, {})
                          : jsx(ColorDot, { tone: w.proved_lemmas?.length ? 'good' : 'muted', size: 7 }),
                        jsx('span', { className: 'truncate font-semibold text-(--ui-text-primary)', children: w.label }),
                        jsx(Badge, { variant: running ? 'warn' : 'success', size: 'xs', children: running ? 'Working' : 'Done' })
                      ]
                    }),
                    w.session_id && host.openSession
                      ? jsx(Button, {
                          size: 'xs',
                          variant: 'ghost',
                          onClick: () => host.openSession(w.session_id),
                          children: 'Chat'
                        })
                      : null
                  ]
                }),
                w.target
                  ? jsx('button', {
                      type: 'button',
                      onClick: () => onSelectTarget && onSelectTarget(w.target_raw || w.target),
                      className: 'w-fit truncate font-mono text-[0.68rem] text-(--ui-text-secondary) underline-offset-2 hover:underline',
                      children: w.target
                    })
                  : null,
                jsx('div', {
                  className: 'line-clamp-2 text-xs leading-snug text-(--ui-text-secondary)',
                  children: w.latest_action
                }),
                jsxs('div', {
                  className: 'mt-auto flex items-center justify-between pt-0.5 text-xs tabular-nums text-(--ui-text-tertiary)',
                  children: [
                    jsx('span', { children: `${w.tool_calls} tool ${w.tool_calls === 1 ? 'call' : 'calls'}` }),
                    jsx('span', { children: w.last_activity_at ? formatEpochAgo(w.last_activity_at) : '' })
                  ]
                })
              ]
            },
            w.session_id
          )
        })
      })
    ]
  })
}

function buildFallbackEvents(project) {
  const byId = new Map((project?.lemmas || []).map(l => [l.id, l]))
  const out = []
  for (const a of (project?.attempts || []).slice(0, 12)) {
    const lem = byId.get(a.lemma_id)
    const lname = lem?.name || (a.lemma_id || '').split(':').pop() || 'lemma'
    const tone = a.outcome === 'proved' ? 'good' : a.outcome === 'failed' || a.outcome === 'disproved' ? 'bad' : 'warn'
    const doc = lem ? extractLeanDocComment(lem.code) : ''
    const richDetail =
      a.outcome === 'proved'
        ? doc || (lem?.statement || '').replace(/\s+/g, ' ').slice(0, 140) || 'Verified by lake build + #print axioms'
        : a.strategy || ''
    out.push({
      ts: a.created_at || 0,
      actor: a.outcome === 'proved' ? 'Verifier' : 'Worker',
      role: 'worker',
      session_id: a.session_id || '',
      kind: a.outcome === 'proved' ? 'proved' : 'attempt',
      target: lname,
      summary: a.outcome === 'proved' ? `Proved ${lname}` : `${statusMeta(a.outcome).label}: ${lname}`,
      detail: richDetail,
      tone
    })
  }
  return out
}

function RecentActivityTicker({ project, activity, onOpenAll }) {
  const events = activity?.events?.length ? activity.events : buildFallbackEvents(project)
  if (!events || events.length === 0) return null

  return jsxs('div', {
    className: 'rounded-md border border-(--ui-stroke-secondary) bg-(--ui-bg-secondary)/30 p-2.5 text-xs',
    children: [
      jsxs('div', {
        className: 'mb-1.5 flex items-center justify-between gap-2',
        children: [
          jsxs('div', {
            className: 'flex items-center gap-2',
            children: [
              project?.campaign?.status === 'running' ? jsx(GlyphSpinner, {}) : jsx(ColorDot, { tone: 'good', size: 7 }),
              jsx('span', {
                className: 'text-xs font-medium text-(--ui-text-secondary)',
                children: 'Recent progress'
              })
            ]
          }),
          jsx(Button, {
            size: 'xs',
            variant: 'ghost',
            onClick: onOpenAll,
            children: `All activity (${events.length})`
          })
        ]
      }),
      jsx('div', {
        className: 'flex flex-col divide-y divide-(--ui-stroke-secondary)/40',
        children: events.slice(0, 6).map((ev, idx) =>
          jsxs(
            'div',
            {
              className: 'flex items-start justify-between gap-2 py-1.5',
              children: [
                jsxs('div', {
                  className: 'flex min-w-0 items-start gap-2',
                  children: [
                    jsx('span', { className: 'mt-1', children: jsx(ColorDot, { tone: ev.tone || 'muted', size: 7 }) }),
                    jsxs('div', {
                      className: 'min-w-0',
                      children: [
                        jsxs('div', {
                          className: 'flex flex-wrap items-baseline gap-1.5',
                          children: [
                            jsx('span', { className: 'font-semibold text-(--ui-text-primary)', children: ev.actor }),
                            jsx('span', { className: 'text-(--ui-text-secondary)', children: ev.summary })
                          ]
                        }),
                        ev.detail
                          ? jsx('div', {
                              className: 'mt-0.5 truncate text-xs text-(--ui-text-tertiary)',
                              children: ev.detail
                            })
                          : null
                      ]
                    })
                  ]
                }),
                jsx('span', {
                  className: 'shrink-0 text-xs tabular-nums text-(--ui-text-tertiary)',
                  children: ev.ts ? formatEpochAgo(ev.ts) : ''
                })
              ]
            },
            `${ev.ts}-${idx}`
          )
        )
      })
    ]
  })
}

function LiveActivityPanel({ project, activity, logData }) {
  const [filter, setFilter] = useState('all')
  const [showRaw, setShowRaw] = useState(false)
  const camp = project?.campaign || null
  const rounds = [...(camp?.rounds || [])].reverse()
  const hints = camp?.user_hints || []
  const rawEvents = activity?.events?.length ? activity.events : buildFallbackEvents(project)

  const filteredEvents = useMemo(() => {
    if (filter === 'all') return rawEvents
    if (filter === 'proved') return rawEvents.filter(e => e.kind === 'proved' || e.kind === 'decomposed')
    if (filter === 'lean') return rawEvents.filter(e => e.kind === 'lean_check' || e.kind === 'lean_goal')
    if (filter === 'issues') return rawEvents.filter(e => e.tone === 'bad' || e.kind === 'attempt')
    return rawEvents
  }, [rawEvents, filter])

  return jsxs('div', {
    className: 'flex flex-col gap-3',
    children: [
      jsxs('div', {
        className: 'rounded-md border border-(--ui-stroke-secondary) bg-(--ui-bg-primary) p-2.5 text-xs',
        children: [
          jsxs('div', {
            className: 'mb-2 flex flex-wrap items-center justify-between gap-2',
            children: [
              jsx('span', {
                className: 'text-xs font-medium text-(--ui-text-secondary)',
                children: `Proof activity (${filteredEvents.length})`
              }),
              jsxs('div', {
                className: 'flex flex-wrap items-center gap-1',
                children: [
                  ['all', 'All'],
                  ['proved', 'Proved & splits'],
                  ['lean', 'Lean checks'],
                  ['issues', 'Errors & notes']
                ].map(([k, lbl]) =>
                  jsx(
                    Button,
                    {
                      size: 'xs',
                      variant: filter === k ? 'secondary' : 'ghost',
                      onClick: () => setFilter(k),
                      children: lbl
                    },
                    k
                  )
                )
              })
            ]
          }),
          filteredEvents.length === 0
            ? jsx('div', {
                className: 'py-4 text-center text-(--ui-text-tertiary)',
                children:
                  camp?.status === 'running'
                    ? 'Workers are starting up. Tool calls and Lean checks will stream here automatically.'
                    : 'No matching activity recorded yet.'
              })
            : jsx('div', {
                className: 'flex flex-col divide-y divide-(--ui-stroke-secondary)/50',
                style: { maxHeight: '360px', overflowY: 'auto' },
                children: filteredEvents.map((ev, idx) =>
                  jsxs(
                    'div',
                    {
                      className: 'flex items-start justify-between gap-2 py-2',
                      children: [
                        jsxs('div', {
                          className: 'flex min-w-0 items-start gap-2',
                          children: [
                            jsx('span', { className: 'mt-1', children: jsx(ColorDot, { tone: ev.tone || 'muted', size: 7 }) }),
                            jsxs('div', {
                              className: 'min-w-0',
                              children: [
                                jsxs('div', {
                                  className: 'flex flex-wrap items-baseline gap-1.5',
                                  children: [
                                    jsx('span', { className: 'font-semibold text-(--ui-text-primary)', children: ev.actor }),
                                    jsx('span', { className: 'text-(--ui-text-secondary)', children: ev.summary })
                                  ]
                                }),
                                ev.detail
                                  ? jsx('div', {
                                      className: 'mt-0.5 whitespace-pre-wrap text-xs text-(--ui-text-tertiary)',
                                      children: ev.detail
                                    })
                                  : null
                              ]
                            })
                          ]
                        }),
                        jsxs('div', {
                          className: 'flex shrink-0 items-center gap-1.5',
                          children: [
                            jsx('span', {
                              className: 'text-xs tabular-nums text-(--ui-text-tertiary)',
                              children: ev.ts ? formatEpochAgo(ev.ts) : ''
                            }),
                            ev.session_id && host.openSession
                              ? jsx(Button, {
                                  size: 'xs',
                                  variant: 'ghost',
                                  onClick: () => host.openSession(ev.session_id),
                                  children: 'Chat'
                                })
                              : null
                          ]
                        })
                      ]
                    },
                    `${ev.ts}-${idx}`
                  )
                )
              })
        ]
      }),

      hints.length > 0
        ? jsxs('div', {
            className: 'border-t border-(--ui-stroke-secondary)/60 pt-2.5 text-xs',
            children: [
              jsx('div', { className: 'mb-1 text-xs font-medium text-(--ui-text-secondary)', children: 'Steering hints' }),
              jsx('ul', {
                className: 'flex flex-col gap-1 text-(--ui-text-secondary)',
                children: hints.map((h, idx) =>
                  jsxs('li', { children: ['• ', h.text, ' ', jsx('span', { className: 'text-xs tabular-nums text-(--ui-text-tertiary)', children: formatEpochAgo(h.created_at) })] }, idx)
                )
              })
            ]
          })
        : null,

      rounds.length > 0
        ? jsxs('div', {
            className: 'flex flex-col gap-1.5',
            children: [
              jsx('div', {
                className: 'text-xs font-medium text-(--ui-text-secondary)',
                children: `Round history (${rounds.length})`
              }),
              rounds.map(r => {
                const delta = (r.lemmas_closed_after || 0) - (r.lemmas_closed_before || 0)
                const rUsage = camp?.usage?.by_round?.[String(r.round_num)]
                return jsxs(
                  'div',
                  {
                    className: 'rounded-md border border-(--ui-stroke-secondary) bg-(--ui-bg-secondary)/40 p-2.5 text-xs',
                    children: [
                      jsxs('div', {
                        className: 'flex flex-wrap items-center justify-between gap-2',
                        children: [
                          jsxs('div', {
                            className: 'flex items-center gap-1.5',
                            children: [
                              jsx(Badge, {
                                variant: r.status === 'completed' ? 'success' : r.status === 'running' ? 'warn' : r.status === 'blocked' ? 'destructive' : 'muted',
                                size: 'xs',
                                children: r.status
                              }),
                              jsx('span', { className: 'font-semibold', children: `Round ${r.round_num}` }),
                              delta > 0
                                ? jsx(Badge, { variant: 'success', size: 'xs', children: `+${delta} proved` })
                                : null,
                              rUsage && rUsage.cost_usd > 0
                                ? jsx(Badge, {
                                    variant: 'outline',
                                    size: 'xs',
                                    children: `${formatUsd(rUsage.cost_usd)} · ${formatTokens(rUsage.tokens)}`
                                  })
                                : null
                            ]
                          }),
                          jsx('span', {
                            className: 'text-[0.68rem] text-(--ui-text-tertiary)',
                            children: formatEpochAgo(r.started_at)
                          })
                        ]
                      }),
                      r.summary
                        ? jsx('div', {
                            className: 'mt-1.5 whitespace-pre-wrap text-[0.72rem] text-(--ui-text-secondary)',
                            children: r.summary
                          })
                        : null
                    ]
                  },
                  r.id
                )
              })
            ]
          })
        : null,

      logData?.content
        ? jsxs('div', {
            className: 'rounded-md border border-(--ui-stroke-secondary)/70 bg-(--ui-bg-secondary)/30 p-2 text-xs',
            children: [
              jsxs('div', {
                className: 'flex items-center justify-between gap-2',
                children: [
                  jsx(Button, {
                    size: 'xs',
                    variant: 'ghost',
                    onClick: () => setShowRaw(v => !v),
                    children: showRaw ? 'Hide raw Kanban stdout' : 'Show raw Kanban stdout'
                  }),
                  showRaw ? jsx(CopyButton, { text: logData.content, label: 'Copy' }) : null
                ]
              }),
              showRaw
                ? jsx('pre', {
                    className: 'mt-2 overflow-auto rounded border border-(--ui-stroke-secondary)/70 bg-(--ui-bg-primary) p-2 font-mono text-[0.68rem] text-(--ui-text-secondary)',
                    style: { maxHeight: '220px', whiteSpace: 'pre-wrap', wordBreak: 'break-word' },
                    children: logData.content
                  })
                : null
            ]
          })
        : null
    ]
  })
}

function ProofsPage({ rest, launchChat, storage }) {
  const t = usePluginI18n(ID)
  const qc = useQueryClient()
  const pageRef = useRef(null)
  const [isWide, setIsWide] = useState(true)
  const [selectedProjectId, setSelectedProjectIdState] = useState(() => {
    try {
      return String(storage?.get?.('selectedProjectId') || '')
    } catch {
      return ''
    }
  })
  const setSelectedProjectId = pid => {
    setSelectedProjectIdState(pid)
    try {
      storage?.set?.('selectedProjectId', pid)
    } catch {
      // ignore
    }
  }
  const [selectedLemmaId, setSelectedLemmaId] = useState('')
  const [activeTab, setActiveTab] = useState('graph')
  const [newOpen, setNewOpen] = useState(false)
  const [newMode, setNewMode] = useState('chat')

  useEffect(() => {
    const el = pageRef.current
    if (!el || typeof ResizeObserver === 'undefined') return
    const ro = new ResizeObserver(entries => {
      for (const entry of entries) {
        setIsWide(entry.contentRect.width >= 900)
      }
    })
    ro.observe(el)
    return () => ro.disconnect()
  }, [])
  const [modelOverride, setModelOverrideState] = useState(() => {
    try {
      const saved = storage?.get?.('modelOverride')
      if (saved && typeof saved === 'object') {
        return {
          provider: String(saved.provider || ''),
          model: String(saved.model || ''),
          effort: String(saved.effort || '')
        }
      }
    } catch {
      // ignore storage read errors
    }
    return EMPTY_MODEL
  })

  const setModelOverride = next => {
    const clean = {
      provider: String(next?.provider || ''),
      model: String(next?.model || ''),
      effort: String(next?.effort || '')
    }
    setModelOverrideState(clean)
    try {
      storage?.set?.('modelOverride', clean)
    } catch {
      // ignore storage write errors
    }
  }

  const openNewDialog = (mode = 'chat') => {
    setNewMode(mode)
    setNewOpen(true)
  }

  const setupMut = useMutation({
    mutationFn: () => rest('/setup', { method: 'POST', body: {}, timeoutMs: 30_000 }),
    onSuccess: data => {
      host.notify({
        kind: 'info',
        message: data.already_running ? t('setupAlreadyRunning') : t('setupStarted')
      })
      qc.invalidateQueries({ queryKey: [ID, 'status'] })
    },
    onError: err => {
      host.notifyError(err, t('setupFailed'))
    }
  })

  const statusQuery = useQuery({
    queryKey: [ID, 'status'],
    queryFn: () => rest('/status', { timeoutMs: READ_TIMEOUT_MS }),
    refetchInterval: query => (isStatusActive(query?.state?.data) ? POLL_MS * 2 : false),
    refetchIntervalInBackground: true,
    refetchOnWindowFocus: 'always'
  })

  const statusActive = isStatusActive(statusQuery.data)

  const projectsQuery = useQuery({
    queryKey: [ID, 'projects'],
    queryFn: () => rest('/projects', { timeoutMs: READ_TIMEOUT_MS }),
    refetchInterval: query =>
      statusActive || (query?.state?.data?.projects || []).some(p => p.latest_verification?.status === 'running')
        ? POLL_MS
        : false,
    refetchIntervalInBackground: true,
    refetchOnWindowFocus: 'always'
  })

  const draftsQuery = useQuery({
    queryKey: [ID, 'drafts', 'proposed'],
    queryFn: () => rest('/drafts?status=proposed', { timeoutMs: READ_TIMEOUT_MS }),
    refetchInterval: statusActive ? POLL_MS * 2 : false,
    refetchIntervalInBackground: true,
    refetchOnWindowFocus: 'always'
  })

  const projects = projectsQuery.data?.projects || []
  const pendingDrafts = draftsQuery.data?.drafts || []
  const effectiveProjectId = useMemo(() => {
    if (selectedProjectId && projects.some(p => p.id === selectedProjectId)) return selectedProjectId
    return projects[0]?.id || ''
  }, [selectedProjectId, projects])

  const detailQuery = useQuery({
    queryKey: [ID, 'project', effectiveProjectId],
    enabled: Boolean(effectiveProjectId),
    queryFn: () => rest(`/projects/${encodeURIComponent(effectiveProjectId)}`, { timeoutMs: READ_TIMEOUT_MS }),
    refetchInterval: query => (isProjectActive(query?.state?.data?.project) ? POLL_MS : false),
    refetchIntervalInBackground: true,
    refetchOnWindowFocus: 'always'
  })

  const project = detailQuery.data?.project || null
  const campaignRunning = project?.campaign?.status === 'running'

  const logQuery = useQuery({
    queryKey: [ID, 'campaign-log', effectiveProjectId],
    enabled: Boolean(effectiveProjectId && project?.campaign),
    queryFn: () => rest(`/projects/${encodeURIComponent(effectiveProjectId)}/campaign/log`, { timeoutMs: READ_TIMEOUT_MS }),
    refetchInterval: campaignRunning ? 2500 : false,
    refetchIntervalInBackground: true,
    refetchOnWindowFocus: 'always'
  })

  const liveActivity = logQuery.data?.activity || project?.campaign?.activity || null
  const selectLemmaByTarget = target => {
    if (!target || !project?.lemmas) return
    const clean = String(target).split('/').pop()
    const match = project.lemmas.find(
      l => l.name === target || l.module_path === target || (clean && l.module_path?.endsWith(`/${clean}`))
    )
    if (match) setSelectedLemmaId(match.id)
  }

  const effectiveLemmaId = useMemo(() => {
    if (!project || !project.lemmas || project.lemmas.length === 0) return ''
    if (selectedLemmaId && project.lemmas.some(l => l.id === selectedLemmaId)) return selectedLemmaId
    return project.lemmas[0].id
  }, [project, selectedLemmaId])

  const verifyMut = useMutation({
    mutationFn: mode =>
      rest(`/projects/${encodeURIComponent(effectiveProjectId)}/verify`, {
        method: 'POST',
        body: { mode },
        timeoutMs: READ_TIMEOUT_MS
      }),
    onSuccess: data => {
      const v = data.verification
      host.notify({
        kind: 'info',
        message: data.already_running ? t('comparatorAlreadyRunning') : t('comparatorStarted', v?.mode || 'plain')
      })
      qc.invalidateQueries({ queryKey: [ID] })
    },
    onError: err => {
      host.notifyError(err, t('comparatorFailed'))
    }
  })

  const refreshAll = () => {
    haptic('tap')
    qc.invalidateQueries({ queryKey: [ID] })
  }

  const env = statusQuery.data?.environment
  const latestV = project?.latest_verification
  const comparatorRunning = latestV?.status === 'running' || verifyMut.isPending
  const integrity = project?.challenge_integrity

  const allLemmasClosed = Boolean(project && project.lemma_counts.total > 0 && project.lemma_counts.closed === project.lemma_counts.total)

  return jsxs('div', {
    ref: pageRef,
    className: 'flex h-full min-h-0 flex-col gap-3 overflow-y-auto px-4 pb-4 text-(--ui-text-primary)',
    // Clear the 34px frameless desktop titlebar & right-side window-controls overlay on Windows/Linux/macOS.
    style: { paddingTop: 'calc(max(var(--titlebar-height, 0px), 34px) + 10px)' },
    children: [
      jsxs('div', {
        className: 'flex flex-wrap items-center justify-between gap-2 border-b border-(--ui-stroke-secondary) pb-3',
        children: [
          jsxs('div', {
            className: 'flex items-center gap-2.5',
            children: [
              jsx(Codicon, { name: 'beaker', className: 'text-(--ui-accent)' }),
              jsx('h1', { className: 'text-base font-semibold', children: t('pageTitle') }),
              env
                ? env.ready
                  ? jsx(Tip, {
                      label: `${env.runner_mode === 'wsl' ? `WSL (${env.wsl_distro})` : env.runner_mode === 'ssh' ? (env.ssh_target ? `SSH: ${env.ssh_target}` : 'SSH') : 'Local'} · ${env.lean_version} ready`,
                      children: jsx('span', {
                        className: 'inline-flex items-center',
                        children: jsx(ColorDot, { tone: 'good', size: 8 })
                      })
                    })
                  : jsx(Badge, {
                      variant: env.toolchain_ready ? 'warn' : 'destructive',
                      children: env.toolchain_ready
                        ? env.setup?.running
                          ? 'Setting up Mathlib…'
                          : 'Mathlib setup needed'
                        : 'Lean unavailable'
                    })
                : null,
              projects.length > 0 && pendingDrafts.length > 0
                ? jsx(Button, {
                    size: 'xs',
                    variant: activeTab === 'drafts' ? 'secondary' : 'ghost',
                    onClick: () => setActiveTab('drafts'),
                    children: `${pendingDrafts.length} pending ${pendingDrafts.length === 1 ? 'draft' : 'drafts'}`
                  })
                : null
            ]
          }),
          jsxs('div', {
            className: 'flex flex-wrap items-center gap-2',
            children: [
              projects.length > 0
                ? jsx('select', {
                    value: effectiveProjectId,
                    onChange: e => {
                      setSelectedProjectId(e.target.value)
                      setSelectedLemmaId('')
                    },
                    'aria-label': 'Proof project',
                    className:
                      'h-8 rounded-md border border-(--ui-stroke-secondary) bg-(--ui-bg-secondary) px-2 text-xs text-(--ui-text-primary)',
                    children: projects.map(p =>
                      jsx(
                        'option',
                        { value: p.id, children: `${p.title} (${p.lemma_counts.closed}/${p.lemma_counts.total})` },
                        p.id
                      )
                    )
                  })
                : null,
              jsx(ModelPickerField, {
                value: modelOverride,
                onChange: next => {
                  setModelOverride(next)
                  if (project?.id && project?.campaign) {
                    rest(`/projects/${encodeURIComponent(project.id)}/campaign/config`, {
                      method: 'PATCH',
                      body: {
                        model_override: next?.model || '',
                        provider_override: next?.provider || '',
                        reasoning_effort: next?.effort || ''
                      },
                      timeoutMs: 15_000
                    })
                      .then(() => {
                        host.notify({
                          kind: 'success',
                          message: `Primary prover updated for next round: ${next?.model || 'profile default'}.`
                        })
                        invalidate()
                      })
                      .catch(err => host.notifyError(err, 'Could not update primary model.'))
                  }
                },
                compact: true
              }),
              jsx(Button, {
                size: 'sm',
                variant: 'default',
                onClick: () => openNewDialog('chat'),
                children: 'New proof'
              })
            ]
          })
        ]
      }),

      env && env.toolchain_ready && !env.template_ready
        ? jsxs('div', {
            className:
              'flex flex-wrap items-center justify-between gap-2 rounded-md border border-(--ui-stroke-secondary) bg-(--ui-bg-secondary)/60 px-3 py-2.5 text-xs',
            children: [
              jsxs('div', {
                className: 'flex items-center gap-2',
                children: [
                  env.setup?.running ? jsx(GlyphSpinner, {}) : jsx(StatusDot, { tone: 'warn' }),
                  jsx('span', {
                    children: env.setup?.running
                      ? env.setup.message || 'Downloading prebuilt Mathlib base workspace…'
                      : 'Standalone Mathlib base workspace is not initialized yet. Set it up once to enable scratch checking and project scaffolding.'
                  })
                ]
              }),
              jsx(Button, {
                size: 'sm',
                disabled: setupMut.isPending || Boolean(env.setup?.running),
                onClick: () => setupMut.mutate(),
                children: env.setup?.running || setupMut.isPending ? 'Setting up…' : 'Setup Mathlib'
              })
            ]
          })
        : null,

      projects.length === 0 && pendingDrafts.length > 0
        ? jsxs('div', {
            className: 'flex flex-col gap-2',
            children: [
              jsx('span', {
                className: 'text-xs font-medium text-(--ui-text-secondary)',
                children: `Proposed challenges waiting for approval (${pendingDrafts.length})`
              }),
              jsx('div', {
                style: { display: 'grid', gridTemplateColumns: isWide ? 'repeat(2, minmax(0, 1fr))' : 'minmax(0, 1fr)', gap: '8px' },
                children: pendingDrafts.map(d =>
                  jsx(
                    ProofDraftCard,
                    {
                      draftId: d.id,
                      initialDraft: d,
                      rest,
                      launchChat,
                      modelOverride,
                      storage,
                      inChat: false,
                      onLocked: pid => {
                        setSelectedProjectId(pid)
                        setSelectedLemmaId('')
                        setActiveTab('graph')
                        qc.invalidateQueries({ queryKey: [ID] })
                      }
                    },
                    d.id
                  )
                )
              })
            ]
          })
        : null,

      projectsQuery.isError
        ? jsx(ErrorState, {
            title: 'Proof Finder backend unavailable',
            description:
              projectsQuery.error?.message || 'Could not reach /api/plugins/proof-finder.'
          })
        : null,

      !projectsQuery.isLoading && projects.length === 0
        ? jsxs('div', {
            className: 'flex flex-col items-center gap-3',
            children: [
              jsx(EmptyState, {
                title: 'No proof projects yet',
                description:
                  'Draft a theorem statement collaboratively in chat, or paste an explicit Challenge.lean file to lock and prove.'
              }),
              jsxs('div', {
                className: 'flex flex-wrap items-center justify-center gap-2',
                children: [
                  jsx(Button, {
                    size: 'sm',
                    onClick: () => openNewDialog('chat'),
                    children: 'Draft challenge in chat'
                  }),
                  jsx(Button, {
                    size: 'sm',
                    variant: 'outline',
                    onClick: () => openNewDialog('explicit'),
                    children: 'Explicit Lean challenge'
                  })
                ]
              })
            ]
          })
        : null,

      project
        ? jsxs('div', {
            className: 'flex flex-col gap-3',
            children: [
              jsx(CampaignControlStrip, {
                project,
                selectedLemma: (project.lemmas || []).find(l => l.id === effectiveLemmaId) || null,
                modelOverride,
                rest,
                onRunParanoid: () => verifyMut.mutate('paranoid'),
                comparatorRunning
              }),

              jsx(LiveWorkersStrip, {
                activity: liveActivity,
                onSelectTarget: selectLemmaByTarget
              }),

              jsxs('div', {
                className: 'flex flex-wrap items-center justify-between gap-3 border-y border-(--ui-stroke-secondary)/70 py-2 text-xs',
                children: [
                  jsxs('div', {
                    className: 'flex min-w-[200px] flex-1 items-center gap-3',
                    children: [
                      jsx('span', {
                        className: 'shrink-0 font-semibold tabular-nums text-(--ui-text-primary)',
                        children: `${project.lemma_counts.closed}/${project.lemma_counts.total} lemmas proved`
                      }),
                      jsx('div', {
                        className: 'h-1.5 min-w-[90px] max-w-[220px] flex-1 overflow-hidden rounded-full bg-(--ui-bg-tertiary)',
                        children: jsx('div', {
                          style: {
                            height: '100%',
                            width: `${project.lemma_counts.total > 0 ? Math.round((project.lemma_counts.closed / project.lemma_counts.total) * 100) : 0}%`,
                            backgroundColor: 'var(--ui-green)',
                            transition: 'width 240ms cubic-bezier(0.22, 1, 0.36, 1)'
                          }
                        })
                      }),
                      project.status !== 'verified'
                        ? jsx(Badge, { variant: statusMeta(project.status).variant, size: 'xs', children: statusMeta(project.status).label })
                        : null
                    ]
                  }),
                  jsxs('div', {
                    className: 'flex flex-wrap items-center gap-3 text-xs text-(--ui-text-secondary)',
                    children: [
                      jsxs('span', {
                        className: 'inline-flex items-center gap-1.5',
                        children: [
                          jsx(ColorDot, { tone: integrity?.intact ? 'good' : 'bad', size: 7 }),
                          integrity?.intact ? 'Challenge intact' : 'Challenge modified',
                          jsx('span', { className: 'font-mono text-(--ui-text-tertiary)', children: (project.challenge_sha256 || '').slice(0, 8) })
                        ]
                      }),
                      jsxs('span', {
                        className: 'inline-flex items-center gap-1.5',
                        children: [
                          jsx('span', { className: 'text-(--ui-text-tertiary)', children: 'Comparator:' }),
                          latestV
                            ? jsx('span', {
                                className: 'font-medium text-(--ui-text-primary)',
                                children: `${statusMeta(latestV.status).label} (${latestV.mode})`
                              })
                            : allLemmasClosed
                              ? jsx(Button, {
                                  size: 'xs',
                                  variant: 'secondary',
                                  disabled: comparatorRunning,
                                  onClick: () => verifyMut.mutate('plain'),
                                  children: comparatorRunning ? 'Verifying…' : 'Verify proof'
                                })
                              : jsx('span', {
                                  className: 'tabular-nums text-(--ui-text-tertiary)',
                                  children: `Waiting (${project.lemma_counts.total - project.lemma_counts.closed} open)`
                                })
                        ]
                      })
                    ]
                  })
                ]
              }),

              jsxs('div', {
                style: {
                  display: 'grid',
                  gridTemplateColumns: isWide ? 'minmax(0, 7fr) minmax(0, 5fr)' : 'minmax(0, 1fr)',
                  gap: '12px',
                  alignItems: 'start'
                },
                children: [
                  jsxs('div', {
                    className: 'flex min-w-0 flex-col gap-2',
                    children: [
                      jsx(Tabs, {
                        value: activeTab,
                        onValueChange: setActiveTab,
                        children: jsxs(TabsList, {
                          children: [
                            jsx(TabsTrigger, { value: 'graph', children: 'Proof graph' }),
                            jsx(TabsTrigger, {
                              value: 'manuscripts',
                              children: `Manuscripts (${(project.manuscripts || []).length})`
                            }),
                            jsx(TabsTrigger, {
                              value: 'paper',
                              children: project.paper_run?.status === 'approved' ? 'Paper ✓' : 'Paper'
                            }),
                            jsx(TabsTrigger, {
                              value: 'rounds',
                              children: `Live activity (${liveActivity?.events?.length || project.attempts?.length || 0})`
                            }),
                            jsx(TabsTrigger, { value: 'table', children: `Lemmas (${project.lemmas.length})` }),
                            jsx(TabsTrigger, { value: 'comparator', children: `Comparator (${project.verifications.length})` }),
                            pendingDrafts.length > 0
                              ? jsx(TabsTrigger, { value: 'drafts', children: `Drafts (${pendingDrafts.length})` })
                              : null
                          ]
                        })
                      }),

                      activeTab === 'graph'
                        ? jsxs('div', {
                            className: 'flex flex-col gap-2.5',
                            children: [
                              jsx(ProofDagView, {
                                lemmas: project.lemmas,
                                deps: project.deps,
                                selectedId: effectiveLemmaId,
                                onSelect: setSelectedLemmaId,
                                activeTargets: liveActivity?.active_targets || [],
                                campaignRunning
                              }),
                              jsx(RecentActivityTicker, {
                                project,
                                activity: liveActivity,
                                onOpenAll: () => setActiveTab('rounds')
                              })
                            ]
                          })
                        : null,

                      activeTab === 'manuscripts'
                        ? jsx(ManuscriptsPanel, { project })
                        : null,

                      activeTab === 'paper'
                        ? jsx(PaperPanel, {
                            project,
                            rest,
                            onRefresh: () => queryClient.invalidateQueries({ queryKey: ['proof-finder', 'project', project.id] })
                          }, project.id)
                        : null,

                      activeTab === 'table'
                        ? jsx('div', {
                            className: 'overflow-x-auto rounded-md border border-(--ui-stroke-secondary)',
                            children: jsxs('table', {
                              className: 'w-full border-collapse text-left text-xs',
                              children: [
                                jsx('thead', {
                                  className: 'border-b border-(--ui-stroke-secondary) bg-(--ui-bg-secondary)/60 text-[0.7rem] text-(--ui-text-tertiary)',
                                  children: jsxs('tr', {
                                    children: [
                                      jsx('th', { className: 'px-2.5 py-2 font-medium', children: 'Lemma' }),
                                      jsx('th', { className: 'px-2.5 py-2 font-medium', children: 'Status' }),
                                      jsx('th', { className: 'px-2.5 py-2 font-medium', children: 'Attempts' }),
                                      jsx('th', { className: 'px-2.5 py-2 font-medium', children: 'Axioms' }),
                                      jsx('th', { className: 'px-2.5 py-2 text-right font-medium', children: 'Action' })
                                    ]
                                  })
                                }),
                                jsx('tbody', {
                                  children: project.lemmas.map(l => {
                                    const m = statusMeta(l.status)
                                    const isSel = l.id === effectiveLemmaId
                                    return jsxs(
                                      'tr',
                                      {
                                        className: cn(
                                          'border-b border-(--ui-stroke-secondary)/60 last:border-b-0',
                                          isSel ? 'bg-(--ui-bg-tertiary)/50' : ''
                                        ),
                                        children: [
                                          jsxs('td', {
                                            className: 'px-2.5 py-2 font-mono',
                                            children: [l.name, l.is_root ? ' (root)' : '']
                                          }),
                                          jsx('td', {
                                            className: 'px-2.5 py-2',
                                            children: jsx(Badge, { variant: m.variant, size: 'xs', children: m.label })
                                          }),
                                          jsx('td', { className: 'px-2.5 py-2 tabular-nums', children: l.attempts_count }),
                                          jsx('td', {
                                            className: 'px-2.5 py-2 font-mono text-[0.68rem] text-(--ui-text-tertiary)',
                                            children: l.axioms.length ? l.axioms.join(', ') : '—'
                                          }),
                                          jsx('td', {
                                            className: 'px-2.5 py-2 text-right',
                                            children: jsx(Button, {
                                              size: 'xs',
                                              variant: isSel ? 'secondary' : 'ghost',
                                              onClick: () => setSelectedLemmaId(l.id),
                                              children: isSel ? 'Selected' : 'Inspect'
                                            })
                                          })
                                        ]
                                      },
                                      l.id
                                    )
                                  })
                                })
                              ]
                            })
                          })
                        : null,

                      activeTab === 'rounds'
                        ? jsx(LiveActivityPanel, { project, activity: liveActivity, logData: logQuery.data })
                        : null,

                      activeTab === 'drafts'
                        ? pendingDrafts.length === 0
                          ? jsx(EmptyState, {
                              title: 'No pending drafts',
                              description: 'Proposed challenges drafted in chat appear here until locked or dismissed.'
                            })
                          : jsx('div', {
                              className: 'flex flex-col gap-2',
                              children: pendingDrafts.map(d =>
                                jsx(
                                  ProofDraftCard,
                                  {
                                    draftId: d.id,
                                    initialDraft: d,
                                    rest,
                                    launchChat,
                                    modelOverride,
                                    storage,
                                    inChat: false,
                                    onLocked: pid => {
                                      setSelectedProjectId(pid)
                                      setSelectedLemmaId('')
                                      setActiveTab('graph')
                                      qc.invalidateQueries({ queryKey: [ID] })
                                    }
                                  },
                                  d.id
                                )
                              )
                            })
                        : null,

                      activeTab === 'comparator'
                        ? jsxs('div', {
                            className: 'flex flex-col divide-y divide-(--ui-stroke-secondary)/70 rounded-md border border-(--ui-stroke-secondary) bg-(--ui-bg-secondary)/30 text-xs',
                            children: [
                              jsxs('div', {
                                className: 'flex flex-wrap items-center justify-between gap-2 px-3 py-2.5',
                                children: [
                                  jsx('span', {
                                    className: 'text-(--ui-text-secondary)',
                                    children: allLemmasClosed
                                      ? 'All lemmas closed. Ready for independent bwrap + nanoda kernel verification.'
                                      : `Comparator unlocks automatically once the remaining ${project.lemma_counts.total - project.lemma_counts.closed} open lemmas are proved.`
                                  }),
                                  jsxs('div', {
                                    className: 'flex items-center gap-1.5',
                                    children: [
                                      jsx(Button, {
                                        size: 'xs',
                                        variant: 'secondary',
                                        disabled: comparatorRunning || !allLemmasClosed,
                                        onClick: () => verifyMut.mutate('plain'),
                                        children: comparatorRunning ? 'Verifying…' : 'Run comparator'
                                      }),
                                      jsx(Button, {
                                        size: 'xs',
                                        variant: 'ghost',
                                        disabled: comparatorRunning || !allLemmasClosed,
                                        onClick: () => verifyMut.mutate('paranoid'),
                                        children: 'Paranoid'
                                      })
                                    ]
                                  })
                                ]
                              }),
                              (project.verifications || []).length === 0
                                ? jsx('div', {
                                    className: 'p-4',
                                    children: jsx(EmptyState, {
                                      title: 'No comparator runs yet',
                                      description: 'Runs automatically once every lemma is proved, or manually from the buttons above.'
                                    })
                                  })
                                : project.verifications.map(v => {
                                    const vm = statusMeta(v.status)
                                    return jsxs(
                                      'div',
                                      {
                                        className: 'px-3 py-2.5',
                                        children: [
                                          jsxs('div', {
                                            className: 'flex flex-wrap items-center justify-between gap-2',
                                            children: [
                                              jsxs('div', {
                                                className: 'flex items-center gap-2',
                                                children: [
                                                  jsx(Badge, { variant: vm.variant, size: 'xs', children: vm.label }),
                                                  jsx('span', { className: 'font-medium text-(--ui-text-primary)', children: `Run #${v.id} (${v.mode})` }),
                                                  v.exit_code !== null && v.exit_code !== undefined
                                                    ? jsx('span', { className: 'font-mono text-xs text-(--ui-text-tertiary)', children: `rc=${v.exit_code}` })
                                                    : null
                                                ]
                                              }),
                                              jsx('span', {
                                                className: 'text-xs tabular-nums text-(--ui-text-tertiary)',
                                                children: formatEpochAgo(v.started_at)
                                              })
                                            ]
                                          }),
                                          v.kernels && v.kernels.length > 0
                                            ? jsx('div', {
                                                className: 'mt-1 text-xs text-(--ui-text-secondary)',
                                                children: `Kernels accepted: ${v.kernels.join(', ')}`
                                              })
                                            : null,
                                          v.output_tail
                                            ? jsx('pre', {
                                                className: 'mt-2 max-h-56 overflow-auto rounded bg-(--ui-bg-primary) px-3 py-2 font-mono text-xs text-(--ui-text-secondary)',
                                                children: v.output_tail
                                              })
                                            : null
                                        ]
                                      },
                                      v.id
                                    )
                                  })
                            ]
                          })
                        : null
                    ]
                  }),

                  jsx('div', {
                    className: 'min-w-0 rounded-md border border-(--ui-stroke-secondary) bg-(--ui-bg-primary) p-3',
                    children: jsx(LemmaInspector, {
                      project,
                      lemmaId: effectiveLemmaId,
                      modelOverride,
                      rest,
                      launchChat,
                      campaignRunning
                    })
                  })
                ]
              })
            ]
          })
        : null,

      jsx(NewProjectDialog, {
        open: newOpen,
        onOpenChange: setNewOpen,
        initialMode: newMode,
        modelOverride,
        onModelOverrideChange: setModelOverride,
        rest,
        launchChat,
        onCreated: pid => {
          setSelectedProjectId(pid)
          setSelectedLemmaId('')
          qc.invalidateQueries({ queryKey: [ID] })
        }
      })
    ]
  })
}

function ProofStatusChip({ rest }) {
  const statusQuery = useQuery({
    queryKey: [ID, 'status', 'summary'],
    queryFn: () => rest('/status?include_environment=false', { timeoutMs: READ_TIMEOUT_MS }),
    refetchInterval: query => (isStatusActive(query?.state?.data) ? POLL_MS * 2 : false),
    refetchIntervalInBackground: true,
    refetchOnWindowFocus: 'always'
  })

  const d = statusQuery.data
  if (!d || (!d.projects_count && !d.running_verifications)) return null
  const tone = d.running_verifications > 0 ? 'warn' : d.closed_lemmas === d.total_lemmas && d.total_lemmas > 0 ? 'good' : 'muted'
  const label =
    d.running_verifications > 0
      ? `Proofs ${d.closed_lemmas}/${d.total_lemmas} · verifying`
      : `Proofs ${d.closed_lemmas}/${d.total_lemmas}`

  return jsx(Tip, {
    label: 'Open Proof Finder',
    children: jsxs('button', {
      type: 'button',
      onClick: () => {
        haptic('tap')
        host.navigate(ROUTE)
      },
      className: cn(
        'inline-flex h-full items-center gap-1.5 px-1.5 text-[0.6875rem] transition-colors',
        'text-(--ui-text-tertiary) hover:bg-(--chrome-action-hover) hover:text-foreground'
      ),
      children: [jsx(StatusDot, { tone }), jsx('span', { className: 'tabular-nums', children: label })]
    })
  })
}

function ProofDraftCard({ draftId, initialDraft, rest, launchChat, modelOverride, storage, inChat = false, onLocked }) {
  const qc = useQueryClient()
  const q = useQuery({
    queryKey: [ID, 'draft', draftId],
    enabled: Boolean(draftId),
    queryFn: () => rest(`/drafts/${encodeURIComponent(draftId)}`, { timeoutMs: READ_TIMEOUT_MS }),
    refetchInterval: false,
    refetchIntervalInBackground: true,
    refetchOnWindowFocus: 'always'
  })

  const draft = q.data?.draft || initialDraft || null
  const [slug, setSlug] = useState(draft?.slug || '')
  const [title, setTitle] = useState(draft?.title || '')
  const [code, setCode] = useState(draft?.challenge_code || '')
  const [maxRounds, setMaxRounds] = useState(6)
  const [workersPerRound, setWorkersPerRound] = useState(6)
  const [plateauRounds, setPlateauRounds] = useState(3)
  const [phaseMode, setPhaseMode] = useState('research')
  const [refereeOverride, setRefereeOverride] = useState(() => {
    try {
      const saved = storage?.get?.('draftRefereeOverride')
      if (saved && typeof saved === 'object' && saved.model) return saved
    } catch {
      // ignore
    }
    return { model: '', provider: '', effort: '' }
  })
  const [showCode, setShowCode] = useState(false)
  const [errMsg, setErrMsg] = useState('')
  const syncedIdRef = useRef('')

  const updateRefereeOverride = next => {
    const clean = next && next.model ? next : { model: '', provider: '', effort: '' }
    setRefereeOverride(clean)
    try {
      storage?.set?.('draftRefereeOverride', clean)
    } catch {
      // ignore
    }
  }

  useEffect(() => {
    if (draft && syncedIdRef.current !== draft.id) {
      syncedIdRef.current = draft.id
      setSlug(draft.slug || '')
      setTitle(draft.title || '')
      setCode(draft.challenge_code || '')
    }
  }, [draft])

  const openInProofs = pid => {
    try {
      if (pid) storage?.set?.('selectedProjectId', pid)
    } catch {
      // ignore
    }
    haptic('tap')
    host.navigate(ROUTE)
  }

  const lockMut = useMutation({
    mutationFn: ({ startCampaign }) =>
      rest(`/drafts/${encodeURIComponent(draftId)}/lock`, {
        method: 'POST',
        body: {
          slug: slug.trim().toLowerCase() || draft?.slug,
          title: title.trim() || draft?.title,
          challenge_code: code || draft?.challenge_code,
          start_campaign: Boolean(startCampaign),
          max_rounds: maxRounds,
          workers_per_round: workersPerRound,
          plateau_rounds: plateauRounds,
          phase: phaseMode,
          model_override: modelOverride?.model || '',
          provider_override: modelOverride?.provider || '',
          reasoning_effort: modelOverride?.effort || '',
          referee_model: refereeOverride?.model || '',
          referee_provider: refereeOverride?.provider || '',
          referee_effort: refereeOverride?.effort || '',
          falsification_track: true
        },
        timeoutMs: 180_000
      }).then(data => ({ ...data, startCampaign })),
    onSuccess: data => {
      setErrMsg('')
      const proj = data.project
      qc.invalidateQueries({ queryKey: [ID] })
      try {
        if (proj?.id) storage?.set?.('selectedProjectId', proj.id)
      } catch {
        // ignore
      }
      if (onLocked && proj?.id) onLocked(proj.id)
      host.notify({
        kind: 'success',
        message: data.startCampaign
          ? `Locked ${proj.id} and launched autonomous Kanban campaign (${maxRounds} rounds).`
          : `Locked challenge ${proj.id} (SHA-256 ${(proj.challenge_sha256 || '').slice(0, 8)}).`
      })
      if (inChat && proj?.id) {
        host.navigate(ROUTE)
      }
    },
    onError: err => {
      setErrMsg(err?.message || String(err))
    }
  })

  const dismissMut = useMutation({
    mutationFn: () => rest(`/drafts/${encodeURIComponent(draftId)}/dismiss`, { method: 'POST', timeoutMs: 15_000 }),
    onSuccess: () => {
      qc.invalidateQueries({ queryKey: [ID] })
    },
    onError: err => {
      setErrMsg(err?.message || String(err))
    }
  })

  if (!draftId) return null
  if (!draft && q.isLoading) {
    return jsxs('div', {
      className: 'my-1 inline-flex items-center gap-2 rounded-md border border-(--ui-stroke-secondary) px-3 py-2 text-xs text-(--ui-text-tertiary)',
      children: [jsx(GlyphSpinner, {}), jsx('span', { children: `Loading challenge proposal ${draftId}…` })]
    })
  }
  if (!draft) return null

  const isLocked = draft.status === 'locked'
  const isDismissed = draft.status === 'dismissed'
  const theoremList = (draft.theorem_names || []).join(', ')

  const requestChanges = async () => {
    haptic('tap')
    const prefix = `Can we adjust the proposed challenge (${slug || draft.slug}): `
    if (typeof host.composer?.setDraft === 'function') {
      await host.composer.setDraft(null, prefix)
      host.composer.focus?.(null)
    }
  }

  return jsxs('div', {
    className:
      'my-1.5 flex flex-col gap-2.5 rounded-lg border border-(--ui-stroke-secondary) bg-(--ui-bg-secondary)/60 p-3 text-xs text-(--ui-text-primary)',
    children: [
      jsxs('div', {
        className: 'flex flex-wrap items-center justify-between gap-2',
        children: [
          jsxs('div', {
            className: 'flex flex-wrap items-center gap-1.5',
            children: [
              jsx(Codicon, { name: isLocked ? 'lock' : 'beaker', className: 'text-(--ui-accent)' }),
              jsx('span', { className: 'font-semibold', children: isLocked ? draft.title : 'Proposed Challenge' }),
              jsx(Badge, {
                variant: isLocked ? 'success' : isDismissed ? 'muted' : 'warn',
                size: 'xs',
                children: isLocked ? `Locked · ${draft.locked_project_id}` : isDismissed ? 'Dismissed' : 'Needs approval'
              }),
              draft.compiles
                ? jsx(Badge, { variant: 'outline', size: 'xs', children: `Compiles · ${draft.sorry_count} sorry` })
                : null,
              draft.blind ? jsx(Badge, { variant: 'muted', size: 'xs', children: 'Blind' }) : null
            ]
          }),
          jsx(Button, {
            type: 'button',
            size: 'xs',
            variant: 'ghost',
            onClick: () => setShowCode(v => !v),
            children: showCode ? 'Hide Challenge.lean' : isLocked ? 'View Challenge.lean' : 'Inspect / edit Lean'
          })
        ]
      }),

      draft.plain_english
        ? jsx('p', {
            className: 'leading-relaxed text-(--ui-text-secondary)',
            children: draft.plain_english
          })
        : null,

      draft.checks_summary
        ? jsxs('div', {
            className: 'flex items-start gap-1.5 rounded border border-(--ui-stroke-secondary)/70 bg-(--ui-bg-primary)/50 px-2 py-1.5 text-[0.7rem] text-(--ui-text-tertiary)',
            children: [
              jsx(StatusDot, { tone: 'good' }),
              jsx('span', { children: draft.checks_summary })
            ]
          })
        : null,

      theoremList
        ? jsxs('div', {
            className: 'text-[0.7rem] text-(--ui-text-tertiary)',
            children: ['Target theorem: ', jsx('code', { className: 'font-mono text-(--ui-text-secondary)', children: theoremList })]
          })
        : null,

      !isLocked && !isDismissed
        ? jsxs('div', {
            style: { display: 'grid', gridTemplateColumns: 'repeat(auto-fit, minmax(180px, 1fr))', gap: '8px' },
            children: [
              jsxs('label', {
                className: 'flex flex-col gap-1 text-[0.7rem] text-(--ui-text-tertiary)',
                children: [
                  jsx('span', { children: 'Project slug' }),
                  jsx(Input, {
                    value: slug,
                    onChange: e => setSlug(e.target.value),
                    className: 'h-7 font-mono text-xs'
                  })
                ]
              }),
              jsxs('label', {
                className: 'flex flex-col gap-1 text-[0.7rem] text-(--ui-text-tertiary)',
                children: [
                  jsx('span', { children: 'Title' }),
                  jsx(Input, {
                    value: title,
                    onChange: e => setTitle(e.target.value),
                    className: 'h-7 text-xs'
                  })
                ]
              })
            ]
          })
        : null,

      !isLocked && !isDismissed
        ? jsxs('div', {
            className: 'flex flex-wrap items-center gap-3 text-[0.7rem] text-(--ui-text-tertiary)',
            children: [
              jsxs('label', {
                className: 'inline-flex items-center gap-1.5',
                children: [
                  jsx('span', { children: 'Mode' }),
                  jsx('select', {
                    value: phaseMode,
                    onChange: e => setPhaseMode(e.target.value),
                    className: 'h-6 rounded border border-(--ui-stroke-secondary) bg-(--ui-bg-primary) px-1.5 text-xs text-(--ui-text-primary)',
                    children: [
                      jsx('option', { value: 'research', children: 'Research (2-phase)' }, 'research'),
                      jsx('option', { value: 'direct', children: 'Direct Lean' }, 'direct')
                    ]
                  })
                ]
              }),
              jsxs('label', {
                className: 'inline-flex items-center gap-1.5',
                children: [
                  jsx('span', { children: 'Rounds' }),
                  jsx('select', {
                    value: maxRounds,
                    onChange: e => setMaxRounds(Number(e.target.value)),
                    className: 'h-6 rounded border border-(--ui-stroke-secondary) bg-(--ui-bg-primary) px-1.5 text-xs text-(--ui-text-primary)',
                    children: [3, 5, 6, 10, 20, 30, 50, 100].map(n => jsx('option', { value: n, children: String(n) }, n))
                  })
                ]
              }),
              jsxs('label', {
                className: 'inline-flex items-center gap-1.5',
                children: [
                  jsx('span', { children: 'Workers/round' }),
                  jsx('select', {
                    value: workersPerRound,
                    onChange: e => setWorkersPerRound(Number(e.target.value)),
                    className: 'h-6 rounded border border-(--ui-stroke-secondary) bg-(--ui-bg-primary) px-1.5 text-xs text-(--ui-text-primary)',
                    children: [2, 3, 4, 6].map(n => jsx('option', { value: n, children: String(n) }, n))
                  })
                ]
              }),
              jsxs('label', {
                className: 'inline-flex items-center gap-1.5',
                children: [
                  jsx('span', { children: 'Plateau' }),
                  jsx('select', {
                    value: plateauRounds,
                    onChange: e => setPlateauRounds(Number(e.target.value)),
                    className: 'h-6 rounded border border-(--ui-stroke-secondary) bg-(--ui-bg-primary) px-1.5 text-xs text-(--ui-text-primary)',
                    children: [0, 2, 3, 5].map(n =>
                      jsx('option', { value: n, children: n === 0 ? 'Off' : `${n} rd` }, n)
                    )
                  })
                ]
              }),
              jsx('span', {
                children: `Model: ${formatModelLabel(modelOverride, 'Profile default')}`
              }),
              phaseMode === 'research'
                ? jsxs('div', {
                    className: 'inline-flex items-center gap-1.5',
                    children: [
                      jsx('span', { children: 'Adversary:' }),
                      jsx(ModelPickerField, {
                        value: refereeOverride,
                        compact: true,
                        onChange: updateRefereeOverride
                      }),
                      refereeOverride?.model
                        ? jsx(Button, {
                            type: 'button',
                            size: 'xs',
                            variant: 'ghost',
                            onClick: () => updateRefereeOverride({ model: '', provider: '', effort: '' }),
                            children: 'Clear'
                          })
                        : null
                    ]
                  })
                : null
            ]
          })
        : null,

      showCode
        ? isLocked || isDismissed
          ? jsx('pre', {
              className:
                'max-h-56 overflow-auto rounded border border-(--ui-stroke-secondary) bg-(--ui-bg-primary) p-2 font-mono text-[0.7rem] leading-relaxed text-(--ui-text-primary)',
              children: draft.challenge_code
            })
          : jsx(Textarea, {
              value: code,
              onChange: e => setCode(e.target.value),
              rows: 8,
              className: 'font-mono text-[0.72rem]'
            })
        : null,

      errMsg ? jsx('div', { className: 'text-xs text-destructive', children: errMsg }) : null,

      !isLocked && !isDismissed
        ? jsxs('div', {
            className: 'flex flex-wrap items-center gap-2 pt-0.5',
            children: [
              jsx(Button, {
                type: 'button',
                size: 'sm',
                disabled: lockMut.isPending,
                onClick: () => lockMut.mutate({ startCampaign: true }),
                children: lockMut.isPending ? 'Locking & launching…' : 'Lock & launch campaign'
              }),
              jsx(Button, {
                type: 'button',
                size: 'sm',
                variant: 'secondary',
                disabled: lockMut.isPending,
                onClick: () => lockMut.mutate({ startCampaign: false }),
                children: 'Lock only'
              }),
              inChat
                ? jsx(Button, {
                    type: 'button',
                    size: 'sm',
                    variant: 'ghost',
                    disabled: lockMut.isPending,
                    onClick: () => void requestChanges(),
                    children: 'Request changes'
                  })
                : jsx(Button, {
                    type: 'button',
                    size: 'sm',
                    variant: 'ghost',
                    disabled: dismissMut.isPending,
                    onClick: () => dismissMut.mutate(),
                    children: 'Dismiss'
                  })
            ]
          })
        : isLocked
          ? jsxs('div', {
              className: 'flex flex-wrap items-center gap-2 pt-0.5',
              children: [
                jsx(Button, {
                  type: 'button',
                  size: 'xs',
                  variant: 'secondary',
                  onClick: () => openInProofs(draft.locked_project_id),
                  children: 'Open live DAG in Proofs'
                }),
                jsx(Button, {
                  type: 'button',
                  size: 'xs',
                  variant: 'outline',
                  onClick: () => {
                    haptic('tap')
                    host.navigate('/kanban')
                  },
                  children: 'Open Kanban'
                })
              ]
            })
          : null
    ]
  })
}

function ProofDraftDirectiveCard({ attrs, rest, launchChat, storage }) {
  const draftId = (attrs?.id || '').trim()
  let savedModel = EMPTY_MODEL
  try {
    const s = storage?.get?.('modelOverride')
    if (s && typeof s === 'object') savedModel = s
  } catch {
    // ignore
  }
  return jsx(ProofDraftCard, {
    draftId,
    rest,
    launchChat,
    modelOverride: savedModel,
    storage,
    inChat: true
  })
}

function ProofStatusDirectiveCard({ attrs, rest, storage }) {
  const projectId = (attrs?.project || '').trim()
  const q = useQuery({
    queryKey: [ID, 'project', projectId],
    enabled: Boolean(projectId),
    queryFn: () => rest(`/projects/${encodeURIComponent(projectId)}`, { timeoutMs: READ_TIMEOUT_MS }),
    refetchInterval: query => (isProjectActive(query?.state?.data?.project) ? POLL_MS * 2 : false),
    refetchIntervalInBackground: true,
    refetchOnWindowFocus: 'always'
  })

  if (!projectId) return null
  const proj = q.data?.project
  if (q.isLoading) {
    return jsxs('div', {
      className: 'inline-flex items-center gap-2 rounded-md border border-(--ui-stroke-secondary) px-3 py-2 text-xs text-(--ui-text-tertiary)',
      children: [jsx(GlyphSpinner, {}), jsx('span', { children: `Loading proof project ${projectId}…` })]
    })
  }
  if (!proj) return null

  const meta = statusMeta(proj.status)
  const lv = proj.latest_verification
  const camp = proj.campaign
  return jsxs('div', {
    className: 'my-1 flex flex-wrap items-center justify-between gap-3 rounded-md border border-(--ui-stroke-secondary) bg-(--ui-bg-secondary)/60 px-3 py-2 text-xs',
    children: [
      jsxs('div', {
        className: 'flex flex-wrap items-center gap-2',
        children: [
          camp?.status === 'running' ? jsx(GlyphSpinner, {}) : jsx(StatusDot, { tone: meta.tone }),
          jsx('span', { className: 'font-semibold text-(--ui-text-primary)', children: proj.title }),
          jsx(Badge, { variant: meta.variant, size: 'xs', children: meta.label }),
          jsx('span', {
            className: 'tabular-nums text-(--ui-text-secondary)',
            children: `${proj.lemma_counts.closed}/${proj.lemma_counts.total} lemmas`
          }),
          camp
            ? jsx('span', {
                className: 'text-(--ui-text-tertiary)',
                children: `campaign: ${camp.status} (R${camp.current_round}/${camp.max_rounds})`
              })
            : null,
          lv
            ? jsx('span', {
                className: 'text-(--ui-text-tertiary)',
                children: `comparator: ${lv.status} (${lv.mode})`
              })
            : null
        ]
      }),
      jsx(Button, {
        size: 'xs',
        variant: 'secondary',
        onClick: () => {
          try {
            storage?.set?.('selectedProjectId', projectId)
          } catch {
            // ignore
          }
          haptic('tap')
          host.navigate(ROUTE)
        },
        children: 'Open Proof Finder'
      })
    ]
  })
}

export default {
  id: ID,
  name: 'Proof Finder',
  register(ctx) {
    ctx.i18n.register({
      en: {
        pageTitle: 'Proof Finder',
        navLabel: 'Proofs',
        openCommand: 'Open Proof Finder',
        newProjectTitle: 'New Lean 4 proof project',
        draftProjectDesc: 'Collaborate in chat to formalize your idea into a checked Lean 4 Challenge.lean.',
        newProjectDesc: 'Scaffolds a hardlinked Mathlib workspace and locks Challenge.lean by SHA-256.',
        projectCreated: id => `Created proof project ${id}`,
        requiredFields: 'Enter a project slug and Challenge.lean source.',
        comparatorStarted: mode => `Comparator (${mode}) started.`,
        comparatorAlreadyRunning: 'Comparator is already running for this project.',
        comparatorFailed: 'Could not start comparator.',
        checkFailed: 'Lean check failed.',
        sentToChat: name => `Opened chat to work on ${name}.`,
        draftChatStarted: 'Opened a new chat to refine your Challenge.lean statement.',
        draftChatPrefilled: 'Opened a new chat with a Challenge.lean drafting prompt in the composer.',
        proveChatStarted: id => `Opened a new chat to prove project ${id}.`,
        setupStarted: 'Started standalone Mathlib base setup.',
        setupAlreadyRunning: 'Mathlib base setup is already running.',
        setupFailed: 'Could not start Mathlib base setup.',
        openChatFirst: 'Open a chat to send the worker prompt.'
      }
    })

    const launchChat = opts =>
      launchNewChatPrompt({
        ...opts,
        setTimeoutFn: ctx.setTimeout,
        clipboardWrite: ctx.os?.clipboardWrite
      })

    const invalidate = () => {
      queryClient.invalidateQueries({ queryKey: [ID] })
    }

    const events = [
      'plugin.proof-finder.project.created',
      'plugin.proof-finder.project.deleted',
      'plugin.proof-finder.lemma.updated',
      'plugin.proof-finder.lemma.proved',
      'plugin.proof-finder.attempt.recorded',
      'plugin.proof-finder.dag.updated',
      'plugin.proof-finder.verification.started',
      'plugin.proof-finder.verification.finished',
      'plugin.proof-finder.setup.started',
      'plugin.proof-finder.setup.finished',
      'plugin.proof-finder.draft.proposed',
      'plugin.proof-finder.draft.locked',
      'plugin.proof-finder.draft.dismissed',
      'plugin.proof-finder.campaign.started',
      'plugin.proof-finder.campaign.round_started',
      'plugin.proof-finder.campaign.paused',
      'plugin.proof-finder.campaign.finished',
      'plugin.proof-finder.campaign.hint_added',
      'plugin.proof-finder.campaign.hint_removed',
      'plugin.proof-finder.campaign.updated',
      'plugin.proof-finder.campaign.worker_spawned',
      'plugin.proof-finder.manuscript.updated',
      'plugin.proof-finder.manuscript.reviewed',
      'plugin.proof-finder.paper.started',
      'plugin.proof-finder.paper.paused',
      'plugin.proof-finder.paper.referee_started',
      'plugin.proof-finder.paper.revision_started',
      'plugin.proof-finder.paper.approved',
      'plugin.proof-finder.paper.needs_review',
      'plugin.proof-finder.project.disproved'
    ]
    for (const ev of events) {
      if (ctx.onEvent) ctx.onEvent(ev, invalidate)
      else host.onEvent(ev, invalidate)
    }

    const contributions = [
      {
        id: 'page',
        area: ROUTES_AREA,
        title: 'Proof Finder',
        data: { path: ROUTE },
        render: () => jsx(ProofsPage, { rest: ctx.rest, launchChat, storage: ctx.storage })
      },
      {
        id: 'nav',
        area: SIDEBAR_NAV_AREA,
        data: { path: ROUTE, label: 'Proofs', codicon: 'beaker' }
      },
      {
        id: 'open',
        area: PALETTE_AREA,
        data: {
          id: 'proof-finder.open',
          label: 'Open Proof Finder',
          keywords: ['lean', 'proof', 'math', 'comparator', 'dag'],
          run: () => host.navigate(ROUTE)
        }
      },
      {
        id: 'chip',
        area: STATUSBAR_AREAS.right,
        order: 95,
        render: () => jsx(ProofStatusChip, { rest: ctx.rest })
      },
      {
        id: 'proof-status-card',
        area: TRANSCRIPT_DIRECTIVE_AREA,
        data: {
          name: 'proof-status',
          render: ({ attrs }) => jsx(ProofStatusDirectiveCard, { attrs, rest: ctx.rest, storage: ctx.storage })
        }
      },
      {
        id: 'proof-draft-card',
        area: TRANSCRIPT_DIRECTIVE_AREA,
        data: {
          name: 'proof-draft',
          render: ({ attrs }) => jsx(ProofDraftDirectiveCard, { attrs, rest: ctx.rest, launchChat, storage: ctx.storage })
        }
      }
    ]
    if (ctx.registerMany) {
      ctx.registerMany(contributions)
    } else {
      for (const c of contributions) ctx.register(c)
    }
  }
}
