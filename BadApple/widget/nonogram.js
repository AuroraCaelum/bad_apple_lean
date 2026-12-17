// Bad Apple nonogram board (Lean infoview panel widget)
//
// Props passed by the `play` tactic:
//   label    frame number as a string ("0019")
//   w, h     screen size
//   bits     frame bits (hex, most significant digit first). Bit w*i + j is row i, column j; 1 is white
//   rows     row clues: blocks separated by spaces, lines by commas ("2,,1 3" = [[2], [], [1, 3]])
//   cols     column clues (same format)
//   givens   fixed cells: "193b,188w" = cell 193 is black, cell 188 is white
//   rowChars width of the row clue area (characters); the maximum over the clip, so the board size stays fixed
//   colCount height of the column clue area (numbers); the maximum over the clip
//   proof    name of the theorem that proved uniqueness, or "inline" if it was proved on the spot
import * as React from 'react'

const e = React.createElement

const U = 10            // side of one cell
const FONT = 8.5        // clue number size
const CHAR_W = 0.6 * FONT
const LINE = 9          // line spacing of column clues
const GAP = 4
const PAD = 2
const ACCENT = '#e5484d'

function bitAt(hex, i) {
  const pos = hex.length - 1 - (i >> 2)
  if (pos < 0) return false
  return ((parseInt(hex[pos], 16) >> (i & 3)) & 1) === 1
}

function parseClues(s) {
  if (typeof s !== 'string') return s || []
  return s.split(',').map((t) => (t ? t.split(' ').map(Number) : []))
}

function parseGivens(s) {
  if (typeof s !== 'string') return s || []
  return s ? s.split(',').map((t) => [Number(t.slice(0, -1)), t.endsWith('w')]) : []
}

export default function NonogramBoard(props) {
  const { label = '', w, h, bits = '0', proof = '' } = props
  const rows = parseClues(props.rows)
  const cols = parseClues(props.cols)
  const givens = parseGivens(props.givens)
  const rowChars = Math.max(props.rowChars || 0, ...rows.map(r => (r.length ? r.join(' ') : '0').length))
  const colCount = Math.max(props.colCount || 0, ...cols.map(c => Math.max(c.length, 1)))

  const rowHintW = Math.ceil(rowChars * CHAR_W) + GAP * 2
  const colHintH = colCount * LINE + GAP
  const ox = PAD + rowHintW
  const oy = PAD + colHintH
  const width = ox + w * U + PAD
  const height = oy + h * U + PAD

  const fg = { fill: 'var(--vscode-editor-foreground, #d4d4d4)' }
  const dim = { fill: 'var(--vscode-editor-foreground, #d4d4d4)', opacity: 0.35 }
  const text = { fontFamily: 'var(--vscode-editor-font-family, monospace)', fontSize: FONT }

  // White cells: one rectangle per run in each row
  const cells = []
  for (let i = 0; i < h; i++) {
    let start = -1
    for (let j = 0; j <= w; j++) {
      const on = j < w && bitAt(bits, w * i + j)
      if (on && start < 0) start = j
      if (!on && start >= 0) {
        cells.push(e('rect', { x: ox + start * U, y: oy + i * U, width: (j - start) * U, height: U, fill: '#ffffff' }))
        start = -1
      }
    }
  }

  // Guide lines every five cells
  const grid = []
  for (let j = 5; j < w; j += 5) {
    grid.push(e('line', { x1: ox + j * U, y1: oy, x2: ox + j * U, y2: oy + h * U }))
  }
  for (let i = 5; i < h; i += 5) {
    grid.push(e('line', { x1: ox, y1: oy + i * U, x2: ox + w * U, y2: oy + i * U }))
  }

  // Row clues: left of the board, right-aligned
  const rowHints = rows.map((r, i) =>
    e('text', {
      x: ox - GAP, y: oy + i * U + U * 0.8, textAnchor: 'end',
      style: { ...text, ...(r.length ? fg : dim) },
    }, r.length ? r.join(' ') : '0'))

  // Column clues: above the board, bottom-aligned. Multi-digit numbers are squeezed to the cell width
  const colHints = []
  cols.forEach((c, j) => {
    const nums = c.length ? c : [0]
    nums.forEach((n, k) => {
      const s = String(n)
      const attrs = {
        x: ox + j * U + U / 2, y: oy - GAP - (nums.length - 1 - k) * LINE,
        textAnchor: 'middle', style: { ...text, ...(c.length ? fg : dim) },
      }
      // Multi-digit numbers get a smaller font and are squeezed to the cell width so they do not touch the next column
      if (s.length > 1) {
        attrs.style = { ...attrs.style, fontSize: s.length === 2 ? FONT * 0.85 : FONT * 0.75 }
        attrs.textLength = U - 2
        attrs.lengthAdjust = 'spacingAndGlyphs'
      }
      colHints.push(e('text', attrs, s))
    })
  })

  // Fixed cell markers
  const marks = givens.map(([k, white]) => {
    const i = Math.floor(k / w), j = k % w
    return e('circle', {
      cx: ox + j * U + U / 2, cy: oy + i * U + U / 2, r: U * 0.3,
      fill: 'none', stroke: ACCENT, strokeWidth: 1.4,
      strokeDasharray: white ? 'none' : '2 1.2',
    })
  })

  const caption = proof && proof !== 'inline' ? proof : (proof === 'inline' ? 'proved here' : '')

  return e('div', { style: { padding: '4px 0' } },
    e('svg', {
      viewBox: `0 0 ${width} ${height}`, width: '100%',
      style: { display: 'block' }, shapeRendering: 'crispEdges',
    },
      e('text', { x: PAD + GAP, y: PAD + FONT + 2, style: { ...text, ...fg, fontWeight: 'bold' } }, label),
      caption ? e('text', { x: PAD + GAP, y: PAD + FONT * 2 + 5, style: { ...text, ...dim, fontSize: FONT * 0.8 } }, caption) : null,
      e('g', null, ...rowHints),
      e('g', null, ...colHints),
      e('rect', { x: ox, y: oy, width: w * U, height: h * U, fill: '#000000' }),
      e('g', null, ...cells),
      // Guide lines are one screen pixel wide at any zoom level
      e('g', { stroke: '#808080', strokeOpacity: 0.5, strokeWidth: 1, vectorEffect: 'non-scaling-stroke' }, ...grid),
      e('rect', { x: ox, y: oy, width: w * U, height: h * U, fill: 'none', stroke: '#9a9a9a', strokeWidth: 1.5, vectorEffect: 'non-scaling-stroke' }),
      e('g', { shapeRendering: 'geometricPrecision' }, ...marks)))
}
