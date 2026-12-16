/**
 * Static and runtime checks for desktop/plugin.js:
 *  - verifies imports are strictly limited to @hermes/plugin-sdk, react, react/jsx-runtime
 *  - verifies no hardcoded hex/rgb colors appear in UI styles
 *  - verifies register(ctx) registers all 5 areas + event listeners cleanly
 *  - verifies layoutProofDag produces non-overlapping layered coordinates
 *  - verifies every useQuery call configures live polling with refetchIntervalInBackground: true
 *  - renders PaperPanel: every request goes through ctx.rest, idle runs do not poll, run changes
 *    refetch once (never on mount), and the PDF shows from a blob: URL instead of a bare /api link
 *    (Save PDF only on WebKit browsers, whose PDF viewer the Webapp's inherited CSP blocks)
 */

import assert from 'node:assert/strict'
import fs from 'node:fs'
import path from 'node:path'
import { fileURLToPath } from 'node:url'
import vm from 'node:vm'

const __dirname = path.dirname(fileURLToPath(import.meta.url))
const pluginPath = path.resolve(__dirname, '../../desktop/plugin.js')
const src = fs.readFileSync(pluginPath, 'utf8')

// 1. Check imports: only @hermes/plugin-sdk, react, react/jsx-runtime.
const allowedImports = new Set(['@hermes/plugin-sdk', 'react', 'react/jsx-runtime'])
const importMatches = [...src.matchAll(/from\s+['"]([^'"]+)['"]/g)]
assert.ok(importMatches.length >= 3, 'expected at least 3 ESM imports')
for (const m of importMatches) {
  assert.ok(allowedImports.has(m[1]), `disallowed import specifier: ${m[1]}`)
}

// 2. Check no hardcoded hex/rgb colors.
assert.equal(src.match(/#[0-9a-fA-F]{3,8}\b/), null, 'hardcoded hex color found in desktop/plugin.js')
assert.equal(src.match(/\brgba?\s*\(/), null, 'hardcoded rgb()/rgba() color found in desktop/plugin.js')

// 3. Check every useQuery sets refetchIntervalInBackground: true.
function extractCallBlocks(text, marker) {
  const blocks = []
  let idx = 0
  while ((idx = text.indexOf(marker, idx)) !== -1) {
    const start = idx + marker.length - 1
    let depth = 0
    let end = start
    for (; end < text.length; end += 1) {
      const ch = text[end]
      if (ch === '{') depth += 1
      else if (ch === '}') {
        depth -= 1
        if (depth === 0) break
      }
    }
    blocks.push(text.slice(idx, end + 1))
    idx = end + 1
  }
  return blocks
}
const queryBlocks = extractCallBlocks(src, 'useQuery({')
assert.ok(queryBlocks.length >= 4, `expected >= 4 useQuery calls, found ${queryBlocks.length}`)
for (const block of queryBlocks) {
  assert.ok(
    block.includes('refetchIntervalInBackground: true'),
    `useQuery missing refetchIntervalInBackground: true:\n${block.slice(0, 180)}`
  )
  assert.ok(
    block.includes("refetchOnWindowFocus: 'always'"),
    `useQuery missing refetchOnWindowFocus: 'always':\n${block.slice(0, 180)}`
  )
}

// 4. Evaluate module via Node SourceTextModule (or transformed CommonJS check) to test register() + layoutProofDag.
const stubSdkNames = [
  'Badge', 'Button', 'cn', 'Codicon', 'CopyButton',
  'Dialog', 'DialogContent', 'DialogDescription', 'DialogFooter', 'DialogHeader', 'DialogTitle',
  'DropdownMenu', 'DropdownMenuContent', 'DropdownMenuTrigger',
  'EmptyState', 'ErrorState', 'formatAgo', 'GlyphSpinner', 'haptic', 'host', 'Input',
  'ModelCatalogMenu', 'ModelMenuCloseContext',
  'PALETTE_AREA', 'queryClient', 'reasoningEffortLabel', 'ROUTES_AREA', 'SIDEBAR_NAV_AREA', 'STATUSBAR_AREAS',
  'StatusDot', 'Tabs', 'TabsList', 'TabsTrigger', 'Textarea', 'Tip', 'TRANSCRIPT_DIRECTIVE_AREA',
  'useMutation', 'usePluginI18n', 'useQuery', 'useQueryClient'
]

const stubEvents = []
// Hooks delegate to a swappable runtime so section 8 can render components across re-renders.
const defaultHooks = {
  useEffect: () => {},
  useMemo: fn => fn(),
  useRef: v => ({ current: v }),
  useState: v => [v, () => {}],
  useQuery: () => null,
  useMutation: () => null,
  invalidate: () => {}
}
let hooks = defaultHooks
const sdkStub = Object.fromEntries(stubSdkNames.map(k => [k, () => null]))
sdkStub.useQuery = opts => hooks.useQuery(opts)
sdkStub.useMutation = opts => hooks.useMutation(opts)
sdkStub.ModelMenuCloseContext = { Provider: () => null }
sdkStub.reasoningEffortLabel = e => e
sdkStub.ROUTES_AREA = 'routes'
sdkStub.SIDEBAR_NAV_AREA = 'sidebar.nav'
sdkStub.PALETTE_AREA = 'palette'
sdkStub.STATUSBAR_AREAS = { left: 'statusBar.left', right: 'statusBar.right' }
sdkStub.TRANSCRIPT_DIRECTIVE_AREA = 'transcript.directive'
sdkStub.cn = (...xs) => xs.filter(Boolean).join(' ')
sdkStub.queryClient = { invalidateQueries: q => hooks.invalidate(q) }
sdkStub.useQueryClient = () => sdkStub.queryClient
sdkStub.usePluginI18n = () => (k => k)
sdkStub.host = {
  onEvent: (ev, fn) => { stubEvents.push({ ev, fn }) },
  navigate: () => {},
  newChat: () => {},
  openSession: async () => {},
  request: async () => ({}),
  notify: () => {},
  notifyError: () => {},
  composer: { submit: () => true, setDraft: async () => true, focus: () => {} }
}

const reactStub = {
  useEffect: (fn, deps) => hooks.useEffect(fn, deps),
  useMemo: (fn, deps) => hooks.useMemo(fn, deps),
  useRef: v => hooks.useRef(v),
  useState: v => hooks.useState(v)
}
// Browser identity seen by the plugin; section 8 switches it to exercise the Safari fallback.
const testNavigator = { userAgent: '' }
// Observable object URLs: the PDF viewer must create a blob: URL and revoke it when hidden.
const createdBlobs = []
const revokedUrls = []
class TestURL extends URL {
  static createObjectURL(blob) {
    createdBlobs.push(blob)
    return `blob:proof-finder-test/${createdBlobs.length}`
  }

  static revokeObjectURL(url) {
    revokedUrls.push(url)
  }
}
const jsxStub = {
  jsx: (type, props) => ({ type, props }),
  jsxs: (type, props) => ({ type, props })
}

// Transform imports/exports lightly to run in vm without requiring experimental-vm-modules.
const transformed = src
  .replace(/import\s+\{([\s\S]*?)\}\s+from\s+['"]@hermes\/plugin-sdk['"]/g, 'const {$1} = __sdk')
  .replace(/import\s+\{([\s\S]*?)\}\s+from\s+['"]react['"]/g, 'const {$1} = __react')
  .replace(/import\s+\{([\s\S]*?)\}\s+from\s+['"]react\/jsx-runtime['"]/g, 'const {$1} = __jsx')
  .replace(/export\s+function\s+layoutProofDagRadial/g, 'function layoutProofDagRadial')
  .replace(/export\s+function\s+layoutProofDag/g, 'function layoutProofDag')
  .replace(/export\s+default\s+/g, 'const __default = ')
  + '\n__out.default = __default; __out.layoutProofDag = layoutProofDag; __out.layoutProofDagRadial = layoutProofDagRadial; __out.wrapLemmaName = wrapLemmaName; __out.PaperPanel = PaperPanel; __out.pdfInlineUnsupported = pdfInlineUnsupported; __out.ProofsPage = ProofsPage; __out.ModelPickerField = ModelPickerField;\n'

const __out = {}
vm.runInNewContext(transformed, { __sdk: sdkStub, __react: reactStub, __jsx: jsxStub, __out, console, Math, Map, Set, Array, Number, String, Object, Boolean, Date, encodeURIComponent, URL: TestURL, Blob, atob, navigator: testNavigator })

const plugin = __out.default
assert.equal(plugin.id, 'proof-finder')

const registered = []
const i18nBundles = []
plugin.register({
  i18n: { register: b => i18nBundles.push(b) },
  rest: async () => ({}),
  onEvent: (ev, fn) => { stubEvents.push({ ev, fn }) },
  register: item => {
    assert.ok(!Array.isArray(item), 'ctx.register takes a single contribution, not an array (use registerMany)')
    registered.push(item)
  },
  registerMany: items => {
    assert.ok(Array.isArray(items), 'ctx.registerMany expects an array')
    registered.push(...items)
  }
})

assert.equal(i18nBundles.length, 1, 'expected i18n bundle registration')
assert.ok(stubEvents.length >= 6, `expected >= 6 gateway event subscriptions, got ${stubEvents.length}`)
const areas = new Set(registered.map(r => r.area))
for (const expected of ['routes', 'sidebar.nav', 'palette', 'statusBar.right', 'transcript.directive']) {
  assert.ok(areas.has(expected), `missing expected contribution area: ${expected}`)
}

// 5. Verify DAG layout produces layered non-overlapping positions.
const dag = __out.layoutProofDag(
  [
    { id: 'p:root', name: 'root', is_root: true, status: 'working', attempts_count: 2 },
    { id: 'p:h1', name: 'helper_a', is_root: false, status: 'proved', attempts_count: 1 },
    { id: 'p:h2', name: 'helper_b', is_root: false, status: 'open', attempts_count: 0 },
    { id: 'p:leaf', name: 'leaf_c', is_root: false, status: 'proved', attempts_count: 1 }
  ],
  [
    { parent: 'p:root', child: 'p:h1' },
    { parent: 'p:root', child: 'p:h2' },
    { parent: 'p:h1', child: 'p:leaf' },
    { parent: 'p:h2', child: 'p:leaf' }
  ],
  760
)
assert.equal(dag.nodes.length, 4)
assert.equal(dag.edges.length, 4)
const byId = Object.fromEntries(dag.nodes.map(n => [n.lemma.id, n]))
assert.equal(byId['p:root'].layer, 0)
assert.equal(byId['p:h1'].layer, 1)
assert.equal(byId['p:h2'].layer, 1)
assert.equal(byId['p:leaf'].layer, 2)
assert.ok(byId['p:h1'].x + byId['p:h1'].w <= byId['p:h2'].x, 'sibling nodes should not overlap')

// 6. Verify wrapLemmaName breaks CamelCase without overflowing maxLine.
const camelLines = __out.wrapLemmaName('DeterministicFactoringL12AlmostAllUniformRunSimulation', 21)
assert.ok(camelLines.length <= 2, 'wrapLemmaName should emit at most 2 lines')
for (const ln of camelLines) {
  assert.ok(ln.length <= 21, `wrapped line overflowed maxLine=21: ${ln}`)
}

// 7. Stress-test radial constellation layout on a 290-node multi-ring proof DAG.
const bigLemmas = [{ id: 'big:root', name: 'main_theorem', is_root: true, status: 'proved', attempts_count: 1 }]
const bigDeps = []
for (let i = 1; i <= 10; i += 1) {
  bigLemmas.push({ id: `big:l1_${i}`, name: `StageHub${i}`, is_root: false, status: 'proved', attempts_count: 1 })
  bigDeps.push({ parent: 'big:root', child: `big:l1_${i}` })
}
for (let i = 1; i <= 80; i += 1) {
  bigLemmas.push({ id: `big:l2_${i}`, name: `MidEngineLemma${i}`, is_root: false, status: 'proved', attempts_count: 1 })
  bigDeps.push({ parent: `big:l1_${((i - 1) % 10) + 1}`, child: `big:l2_${i}` })
  if (i % 5 === 0) bigDeps.push({ parent: `big:l1_${(i % 10) + 1}`, child: `big:l2_${i}` })
}
for (let i = 1; i <= 199; i += 1) {
  bigLemmas.push({ id: `big:l3_${i}`, name: `LeafHelperModule${i}`, is_root: false, status: i === 199 ? 'working' : 'proved', attempts_count: 1 })
  bigDeps.push({ parent: `big:l2_${((i - 1) % 80) + 1}`, child: `big:l3_${i}` })
}
const rad = __out.layoutProofDagRadial(bigLemmas, bigDeps, 800)
assert.equal(rad.mode, 'radial')
assert.equal(rad.compact, true, '290-node radial graph should activate compact constellation mode')
assert.equal(rad.nodes.length, 290)
assert.equal(rad.edges.length, bigDeps.length)
assert.equal(rad.width, rad.height, 'radial constellation canvas should keep 1:1 circular aspect ratio')
const radById = Object.fromEntries(rad.nodes.map(n => [n.lemma.id, n]))
assert.equal(radById['big:root'].cx, rad.cx, 'single root theorem should sit at radial center X')
assert.equal(radById['big:root'].cy, rad.cy, 'single root theorem should sit at radial center Y')
for (const n of rad.nodes) {
  assert.ok(Number.isFinite(n.cx) && Number.isFinite(n.cy), `NaN radial coordinate for ${n.lemma.id}`)
}
for (const e of rad.edges) {
  assert.ok(typeof e.d === 'string' && e.d.startsWith('M '), `invalid radial edge path: ${e.key}`)
}
// Verify zero center-to-center dot collisions across all 290 nodes.
for (let i = 0; i < rad.nodes.length; i += 1) {
  for (let j = i + 1; j < rad.nodes.length; j += 1) {
    const a = rad.nodes[i]
    const b = rad.nodes[j]
    const dist = Math.hypot(a.cx - b.cx, a.cy - b.cy)
    assert.ok(dist >= a.r + b.r - 0.5, `radial nodes overlap: ${a.lemma.id} and ${b.lemma.id} (dist=${dist.toFixed(1)})`)
  }
}

// 8. PaperPanel, rendered through a minimal hook runtime (state, refs and effects persist across
//    renders; effects re-run only when their deps change, after the previous cleanup).
function createHookRuntime() {
  const slots = []
  let cursor = 0
  let effects = []
  const rt = {
    queries: [],
    mutations: [],
    invalidations: [],
    artifacts: null,
    useState: init => {
      const k = cursor++
      if (!(k in slots)) slots[k] = { value: typeof init === 'function' ? init() : init }
      const slot = slots[k]
      return [slot.value, next => { slot.value = typeof next === 'function' ? next(slot.value) : next }]
    },
    useRef: init => {
      const k = cursor++
      if (!(k in slots)) slots[k] = { current: init }
      return slots[k]
    },
    useMemo: fn => fn(),
    useEffect: (fn, deps) => {
      const k = cursor++
      const prev = slots[k]
      const same = prev && deps && prev.deps && deps.length === prev.deps.length &&
        deps.every((d, j) => Object.is(d, prev.deps[j]))
      if (same) return
      effects.push(() => {
        if (prev && typeof prev.cleanup === 'function') prev.cleanup()
        slots[k] = { deps, cleanup: fn() }
      })
    },
    useQuery: opts => {
      rt.queries.push(opts)
      return { data: rt.artifacts, isLoading: false, isError: false, error: null, refetch: () => {} }
    },
    useMutation: opts => {
      rt.mutations.push(opts)
      return { mutate: () => {}, isPending: false }
    },
    invalidate: q => { rt.invalidations.push(q) },
    render: props => {
      cursor = 0
      effects = []
      rt.queries = []
      rt.mutations = []
      const tree = __out.PaperPanel(props)
      for (const run of effects) run()
      return tree
    }
  }
  return rt
}

function findAll(node, pred, out = []) {
  if (Array.isArray(node)) {
    for (const child of node) findAll(child, pred, out)
  } else if (node && typeof node === 'object') {
    if (pred(node)) out.push(node)
    findAll(node.props?.children, pred, out)
  }
  return out
}
const textOf = n => (typeof n.props?.children === 'string' ? n.props.children : '')
const artifactsQueryOf = rt => rt.queries.find(q => q.queryKey[1] === 'paper-artifacts')
const flushAsync = () => new Promise(resolve => setImmediate(resolve))

const restCalls = []
let restReply = () => ({})
const restStub = async (p, opts) => {
  restCalls.push(p)
  return restReply(p, opts)
}

// 8a. Idle panel: all requests go through ctx.rest, no polling timer, no invalidation on mount.
let rt = createHookRuntime()
hooks = rt
rt.render({ project: { id: 'demo', paper_run: null }, rest: restStub })
assert.ok(artifactsQueryOf(rt), 'PaperPanel should query paper artifacts')
assert.equal(artifactsQueryOf(rt).refetchInterval, false, 'an idle paper panel must not poll artifacts')
await artifactsQueryOf(rt).queryFn()
assert.equal(restCalls.at(-1), '/projects/demo/paper/artifacts')
assert.equal(rt.mutations.length, 3, 'expected start/pause/continue mutations')
for (const m of rt.mutations) await m.mutationFn({ startWithReferee: false })
assert.deepEqual(restCalls.slice(-3), [
  '/projects/demo/paper/start',
  '/projects/demo/paper/pause',
  '/projects/demo/paper/continue'
])
assert.equal(rt.invalidations.length, 0, 'mount must not invalidate (refetchOnMount already fetches)')

// 8b. Active run: polls; refetches exactly once when the run moves, never on mount or project switch.
rt = createHookRuntime()
hooks = rt
const run1 = { id: 7, status: 'authoring', revision_round: 0, max_revisions: 2, updated_at: 100 }
rt.render({ project: { id: 'demo', paper_run: run1 }, rest: restStub })
assert.equal(artifactsQueryOf(rt).refetchInterval, 5000, 'an active paper run should poll artifacts')
assert.equal(rt.invalidations.length, 0, 'mount with an existing run must not invalidate')
rt.render({ project: { id: 'demo', paper_run: { ...run1 } }, rest: restStub })
assert.equal(rt.invalidations.length, 0, 'an unchanged run must not invalidate')
rt.render({ project: { id: 'demo', paper_run: { ...run1, status: 'refereeing', updated_at: 101 } }, rest: restStub })
assert.equal(rt.invalidations.length, 1, 'a run state change should refetch artifacts once')
assert.deepEqual([...rt.invalidations[0].queryKey], ['proof-finder', 'paper-artifacts', 'demo'])
rt.render({ project: { id: 'other', paper_run: { ...run1, id: 9, updated_at: 5 } }, rest: restStub })
assert.equal(rt.invalidations.length, 1, 'a project switch must not invalidate (the new query key fetches)')

// 8c. PDF: no bare /api link; View PDF reads /paper/pdf/data via rest into a blob: URL, Save
//     downloads that URL, Hide revokes it, and a non-PDF payload shows an error, not a frame.
rt = createHookRuntime()
hooks = rt
rt.artifacts = { has_pdf: true, pdf_bytes: 2048, has_tex: true, paper_tex: 'x' }
const pdfProps = {
  project: { id: 'demo', paper_run: { id: 7, status: 'approved', revision_round: 1, max_revisions: 2, updated_at: 200 } },
  rest: restStub
}
let tree = rt.render(pdfProps)
assert.equal(
  findAll(tree, n => n.type === 'a' && /^(\/|https?:)/.test(String(n.props?.href || ''))).length,
  0,
  'PaperPanel must not link API routes directly (fails on Desktop and token-auth Webapp)'
)
const pdfText = '%PDF-1.4 proof-finder test'
restReply = p => (p.endsWith('/paper/pdf/data')
  ? { filename: 'demo-paper.pdf', bytes: pdfText.length, pdf_base64: Buffer.from(pdfText, 'latin1').toString('base64') }
  : {})
const viewBtn = findAll(tree, n => textOf(n).startsWith('View PDF'))[0]
assert.ok(viewBtn, 'expected a View PDF button when has_pdf')
assert.equal(textOf(viewBtn), 'View PDF (2 KB)')
viewBtn.props.onClick()
rt.render(pdfProps)
assert.equal(restCalls.at(-1), '/projects/demo/paper/pdf/data')
await flushAsync()
tree = rt.render(pdfProps)
const frame = findAll(tree, n => n.type === 'iframe')[0]
assert.ok(frame && frame.props.src.startsWith('blob:'), 'PDF should render from a blob: URL')
assert.equal(createdBlobs.at(-1).type, 'application/pdf')
assert.equal(createdBlobs.at(-1).size, pdfText.length)
const saveLink = findAll(tree, n => n.type === 'a' && n.props?.download)[0]
assert.ok(saveLink, 'expected a Save PDF download link')
assert.equal(saveLink.props.download, 'demo-paper.pdf')
assert.equal(saveLink.props.href, frame.props.src)
findAll(tree, n => textOf(n) === 'Hide PDF')[0].props.onClick()
tree = rt.render(pdfProps)
assert.ok(revokedUrls.includes(frame.props.src), 'hiding the PDF must revoke its blob URL')
assert.equal(findAll(tree, n => n.type === 'iframe').length, 0)

restReply = p => (p.endsWith('/paper/pdf/data') ? { pdf_base64: Buffer.from('{"detail":"nope"}').toString('base64') } : {})
findAll(tree, n => textOf(n).startsWith('View PDF'))[0].props.onClick()
const reopenedTree = rt.render(pdfProps)
assert.equal(
  findAll(reopenedTree, n => n.type === 'iframe' && revokedUrls.includes(n.props?.src)).length,
  0,
  'reopening the PDF must not render a previously revoked blob URL'
)
assert.equal(
  findAll(reopenedTree, n => n.type === 'a' && revokedUrls.includes(n.props?.href)).length,
  0,
  'reopening the PDF must not link a previously revoked blob URL'
)
await flushAsync()
tree = rt.render(pdfProps)
assert.equal(findAll(tree, n => n.type === 'iframe').length, 0, 'a non-PDF payload must not render a frame')
assert.equal(
  findAll(tree, n => textOf(n) === 'Could not load the PDF: The server did not return a PDF file.').length,
  1,
  'a non-PDF payload should show the PDF error state'
)

// 8d. WebKit browsers (Safari, every iOS browser) get Save PDF instead of a frame their PDF viewer
//     cannot fill under the Webapp's inherited CSP; Chromium, Firefox and Electron keep the frame.
const UA = {
  safariMac: 'Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/27.2 Safari/605.1.15',
  safariIpad: 'Mozilla/5.0 (iPad; CPU OS 27_2 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/27.2 Mobile/15E148 Safari/604.1',
  chromeIos: 'Mozilla/5.0 (iPhone; CPU iPhone OS 27_2 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) CriOS/140.0.0.0 Mobile/15E148 Safari/604.1',
  chromeMac: 'Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/140.0.0.0 Safari/537.36',
  edgeWin: 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/140.0.0.0 Safari/537.36 Edg/140.0.0.0',
  firefoxMac: 'Mozilla/5.0 (Macintosh; Intel Mac OS X 10.15; rv:140.0) Gecko/20100101 Firefox/140.0',
  electron: 'Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Hermes/1.0 Chrome/140.0.0.0 Electron/40.0.0 Safari/537.36'
}
for (const key of ['safariMac', 'safariIpad', 'chromeIos']) {
  assert.equal(__out.pdfInlineUnsupported(UA[key]), true, `${key} should fall back to Save PDF`)
}
for (const key of ['chromeMac', 'edgeWin', 'firefoxMac', 'electron']) {
  assert.equal(__out.pdfInlineUnsupported(UA[key]), false, `${key} should keep the inline PDF frame`)
}

testNavigator.userAgent = UA.safariMac
rt = createHookRuntime()
hooks = rt
rt.artifacts = { has_pdf: true, pdf_bytes: 2048, has_tex: true, paper_tex: 'x' }
restReply = p => (p.endsWith('/paper/pdf/data')
  ? { filename: 'demo-paper.pdf', bytes: pdfText.length, pdf_base64: Buffer.from(pdfText, 'latin1').toString('base64') }
  : {})
tree = rt.render(pdfProps)
const safariBtn = findAll(tree, n => textOf(n) === 'PDF (2 KB)')[0]
assert.ok(safariBtn, 'Safari should get a PDF button that does not promise an inline view')
safariBtn.props.onClick()
rt.render(pdfProps)
assert.equal(restCalls.at(-1), '/projects/demo/paper/pdf/data')
await flushAsync()
tree = rt.render(pdfProps)
assert.equal(findAll(tree, n => n.type === 'iframe').length, 0, 'Safari must not get a blank PDF frame')
assert.equal(
  findAll(tree, n => textOf(n).startsWith('This browser cannot show PDFs inside the Hermes webapp')).length,
  1,
  'Safari should explain why there is no inline view'
)
const safariSave = findAll(tree, n => n.type === 'a' && n.props?.download)[0]
assert.ok(safariSave && safariSave.props.href.startsWith('blob:'), 'Safari should get a Save PDF link to the blob')
assert.equal(safariSave.props.download, 'demo-paper.pdf')
testNavigator.userAgent = ''
hooks = defaultHooks

// 9. ProofsPage header ModelPickerField invalidates via qc (never undeclared invalidate()).
const pageInvalidations = []
const pageErrors = []
const prevNotifyError = sdkStub.host.notifyError
sdkStub.host.notifyError = (err, msg) => { pageErrors.push({ err, msg }) }
hooks = {
  useEffect: () => {},
  useMemo: fn => fn(),
  useRef: v => ({ current: v }),
  useState: init => [typeof init === 'function' ? init() : init, () => {}],
  useQuery: ({ queryKey }) => {
    if (queryKey?.[1] === 'status') return { data: { env: { ready: true } }, isLoading: false }
    if (queryKey?.[1] === 'projects') return { data: { projects: [{ id: 'demo', title: 'Demo', status: 'working', lemma_counts: { closed: 0, total: 1 } }] }, isLoading: false }
    if (queryKey?.[1] === 'project') return { data: { project: { id: 'demo', title: 'Demo', status: 'working', lemma_counts: { closed: 0, total: 1 }, lemmas: [], deps: [], campaign: { id: 1, status: 'running' }, verifications: [] } }, isLoading: false }
    return { data: null, isLoading: false }
  },
  useMutation: () => ({ mutate: () => {}, isPending: false }),
  invalidate: q => pageInvalidations.push(q)
}
const proofsTree = __out.ProofsPage({
  rest: async () => ({ ok: true }),
  launchChat: () => {},
  storage: { get: () => 'demo', set: () => {} }
})
const picker = findAll(proofsTree, n => n.type === __out.ModelPickerField)[0]
assert.ok(picker && typeof picker.props?.onChange === 'function', 'ProofsPage should render header ModelPickerField')
picker.props.onChange({ model: 'gpt-6.3-astra', provider: 'nous', effort: 'high' })
await flushAsync()
sdkStub.host.notifyError = prevNotifyError
hooks = defaultHooks
assert.equal(pageErrors.length, 0, `changing primary model threw error: ${pageErrors[0]?.err}`)
assert.ok(
  pageInvalidations.some(q => Array.isArray(q?.queryKey) && q.queryKey[0] === 'proof-finder'),
  'changing primary model should invalidate proof-finder queries via qc'
)

console.log('desktop/plugin.js checks passed:', {
  areas: [...areas],
  eventListeners: stubEvents.length,
  queryCount: queryBlocks.length,
  dagSize: `${dag.width}x${dag.height}`,
  radial290Size: `${rad.width}x${rad.height} (${rad.rings.length} rings)`
})
