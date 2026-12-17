'use strict';
const vscode = require('vscode');
const path = require('path');
const fs = require('fs');
const {
  findSteps, buildTimeline, speedup, neighborStep, findFitsFromLines, hintTexts, hintMargins, DEFAULT_HINTS,
} = require('./player');

let timer = null;
let status = null;
let session = 0;

function cfg() {
  const c = vscode.workspace.getConfiguration('badApplePlayer');
  return {
    intervalMs: c.get('intervalMs', 300),
    fps: c.get('fps', 15),
    leadInMs: c.get('leadInMs', 3000),
    endHoldFrames: c.get('endHoldFrames', 10),
    axiomsHoldFrames: c.get('axiomsHoldFrames', 25),
    scroll: c.get('scroll', 'top'),
    scrollContext: c.get('scrollContext', 0),
    showStatusBar: c.get('showStatusBar', true),
    openInfoview: c.get('openInfoview', true),
    hints: c.get('hints', true),
    hintStyle: c.get('hintStyle', 'inlay'),
    hintAlign: c.get('hintAlign', true),
    hintFormat: c.get('hintFormat', {}),
    statsFile: c.get('statsFile', 'badapple-stats.json'),
    specFile: c.get('specFile', 'BadApple/Nonogram.lean'),
  };
}

function setStatus(text) {
  if (!status) return;
  if (text && cfg().showStatusBar) { status.text = text; status.show(); }
  else status.hide();
}

/* ---------- Cursor and scrolling ---------- */

function positionOf(doc, line, pos) {
  const text = doc.lineAt(line).text;
  if (pos === 'start') {
    const c = text.search(/\S/);
    return new vscode.Position(line, c < 0 ? 0 : c);
  }
  return doc.lineAt(line).range.end;
}

function moveTo(editor, line, pos, o) {
  if (line < 0 || line >= editor.document.lineCount) return;
  const p = positionOf(editor.document, line, pos);
  editor.selection = new vscode.Selection(p, p);
  if (o.scroll === 'top') {
    const from = Math.max(0, line - o.scrollContext);
    editor.revealRange(new vscode.Range(from, 0, from, 0), vscode.TextEditorRevealType.AtTop);
  } else {
    const how = o.scroll === 'follow'
      ? vscode.TextEditorRevealType.InCenterIfOutsideViewport
      : vscode.TextEditorRevealType.InCenter;
    editor.revealRange(new vscode.Range(p, p), how);
  }
}

/* ---------- Stats file and FitsFrom number hints ---------- */

let stats = null;          // { range, frames: { "0019": { raw, norm } } }
let statsPath = null;
let hintType = null;       // end-of-line hint decoration (created once per hintStyle)
let hintTypeStyle = null;

function workspaceRoot() {
  const f = vscode.workspace.workspaceFolders;
  return f && f.length ? f[0].uri.fsPath : null;
}

function loadStats(o) {
  const root = workspaceRoot();
  if (!root) return null;
  const p = path.isAbsolute(o.statsFile) ? o.statsFile : path.join(root, o.statsFile);
  try {
    const st = fs.statSync(p);
    if (stats && statsPath === p && stats._mtime === st.mtimeMs) return stats;
    stats = JSON.parse(fs.readFileSync(p, 'utf8'));
    stats._mtime = st.mtimeMs;
    statsPath = p;
  } catch (_) {
    stats = null;
  }
  return stats;
}

function specEditor(o) {
  const want = o.specFile.replace(/\\/g, '/');
  return vscode.window.visibleTextEditors.find((e) => e.document.uri.fsPath.replace(/\\/g, '/').endsWith(want));
}

function getHintType(o) {
  if (hintType && hintTypeStyle === o.hintStyle) return hintType;
  if (hintType) hintType.dispose();
  hintTypeStyle = o.hintStyle;
  const after = o.hintStyle === 'comment'
    // like a code comment: the default dark theme's comment color, italic
    ? { color: '#6a9955', fontStyle: 'italic' }
    // like an inlay hint: use the theme's inlay hint colors
    : { color: new vscode.ThemeColor('editorInlayHint.foreground'),
        backgroundColor: new vscode.ThemeColor('editorInlayHint.background'), fontStyle: 'normal' };
  hintType = vscode.window.createTextEditorDecorationType({ after });
  return hintType;
}

function clearHints() {
  if (!hintType) return;
  for (const e of vscode.window.visibleTextEditors) e.setDecorations(hintType, []);
}

/** Shows the values of frame `label` at the end of the FitsFrom lines; clears them when there is no label or no data. */
function applyHints(label, o) {
  if (!o.hints) return;
  const ed = specEditor(o);
  if (!ed) return;
  const t = getHintType(o);
  const fr = label && stats && stats.frames[label] ? stats.frames[label].raw : null;
  if (!fr) { ed.setDecorations(t, []); return; }
  const lines = [];
  for (let i = 0; i < ed.document.lineCount; i++) lines.push(ed.document.lineAt(i).text);
  const where = findFitsFromLines(lines);
  const texts = hintTexts(fr, stats.range || {}, { ...DEFAULT_HINTS, ...o.hintFormat });
  const margins = hintMargins(lines, where, o.hintAlign);
  const items = [];
  for (const [name, text] of Object.entries(texts)) {
    const l = where[name];
    if (l === undefined || l < 0) continue;
    const end = lines[l].length;
    items.push({
      range: new vscode.Range(l, end, l, end),
      renderOptions: { after: {
        contentText: o.hintStyle === 'comment' ? `-- ${text}` : ` ${text} `,
        margin: `0 0 0 ${margins[name]}ch`,
      } },
    });
  }
  ed.setDecorations(t, items);
}

/* ---------- Playback ---------- */

async function stop(message) {
  session++;
  if (timer) { clearTimeout(timer); timer = null; }
  await vscode.commands.executeCommand('setContext', 'badApplePlayer.playing', false);
  setStatus(null);
  if (message) vscode.window.showInformationMessage(message);
}

function scan(editor) {
  const doc = editor.document;
  const lines = [];
  for (let i = 0; i < doc.lineCount; i++) lines.push(doc.lineAt(i).text);
  return findSteps(lines);
}

async function play(fromCursor) {
  const editor = vscode.window.activeTextEditor;
  if (!editor) { vscode.window.showWarningMessage('Bad Apple: no open editor.'); return; }
  if (timer) { await stop('Bad Apple: playback stopped.'); return; }
  const found = scan(editor);
  if (found.theoremLine < 0 || found.playLines.length === 0) {
    vscode.window.showWarningMessage('Bad Apple: could not find a `theorem … : Plays …` line followed by `play` lines.');
    return;
  }
  const o = cfg();
  if (o.hints && !loadStats(o)) {
    vscode.window.showWarningMessage(`Bad Apple: ${o.statsFile} not found, playing without FitsFrom numbers. Create it with tools/collect_stats.py.`);
  }
  let startIndex = 0;
  if (fromCursor) {
    const cur = editor.selection.active.line;
    const k = found.playLines.findIndex((l) => l >= cur);
    startIndex = k < 0 ? found.playLines.length - 1 : k;
  }
  const timeline = buildTimeline(found, o, startIndex);
  const total = found.hasArgs.filter(Boolean).length;
  if (o.openInfoview) {
    try { await vscode.commands.executeCommand('lean4.displayGoal'); } catch (_) { /* skip if the Lean 4 extension is missing */ }
    await vscode.window.showTextDocument(editor.document, editor.viewColumn);
  }
  await vscode.commands.executeCommand('setContext', 'badApplePlayer.playing', true);
  const my = ++session;
  const t0 = Date.now();
  let i = 0;
  const tick = () => {
    if (my !== session) return;
    const now = Date.now() - t0;
    // Late items are processed right away instead of skipped (skipping a line would drop a frame).
    while (i < timeline.length && timeline[i].at <= now) {
      const st = timeline[i++];
      if (st.kind === 'done') {
        const s = speedup(o.intervalMs, o.fps);
        stop(`Bad Apple: playback finished (${total} frames). Speed the recording up ${s.factor}× to get ${o.fps} fps: ${s.ffmpeg}`);
        return;
      }
      moveTo(editor, st.line, st.pos, o);
      // Update the numbers on every frame; keep the last frame's numbers on the final play and the axioms list.
      if (st.kind === 'frame') applyHints(st.label, o);
      else if (st.kind === 'start') applyHints(null, o);
      if (st.kind === 'start') setStatus('$(debug-start) Bad Apple: get ready…');
      else if (st.kind === 'axioms' || st.kind === 'last') setStatus(`$(check) Bad Apple ${total}/${total}`);
      else setStatus(`$(play) Bad Apple ${st.frame}/${total}`);
    }
    if (i < timeline.length) {
      const wait = Math.max(0, timeline[i].at - (Date.now() - t0));
      timer = setTimeout(tick, wait);
    }
  };
  tick();
}

async function step(dir) {
  const editor = vscode.window.activeTextEditor;
  if (!editor) return;
  if (timer) await stop();
  const o = cfg();
  loadStats(o);
  const found = scan(editor);
  const line = neighborStep(found, editor.selection.active.line, dir);
  if (line < 0) return;
  const k = found.playLines.indexOf(line);
  const isFrame = k >= 0 && found.hasArgs[k];
  moveTo(editor, line, isFrame ? 'start' : 'end', o);
  if (isFrame) applyHints(found.labels[k], o);
}

/* ---------- Screen layout ---------- */

async function layout() {
  const o = cfg();
  const root = workspaceRoot();
  const active = vscode.window.activeTextEditor;
  let videoDoc = active && findSteps([...Array(active.document.lineCount).keys()]
    .map((i) => active.document.lineAt(i).text)).theoremLine >= 0 ? active.document : null;
  try {
    if (!videoDoc && root) videoDoc = await vscode.workspace.openTextDocument(path.join(root, 'BadApple', 'Video.lean'));
    const specDoc = await vscode.workspace.openTextDocument(path.join(root, o.specFile));
    // 1) code on the left, infoview on the right
    await vscode.commands.executeCommand('vscode.setEditorLayout', { orientation: 0, groups: [{ size: 0.5 }, { size: 0.5 }] });
    await vscode.window.showTextDocument(videoDoc, { viewColumn: vscode.ViewColumn.One, preview: false });
    try { await vscode.commands.executeCommand('lean4.displayGoal'); } catch (_) { /* skip if missing */ }
    // 2) split the left side; the spec file goes below
    await vscode.window.showTextDocument(videoDoc, { viewColumn: vscode.ViewColumn.One, preview: false });
    await vscode.commands.executeCommand('workbench.action.splitEditorDown');
    const specEd = await vscode.window.showTextDocument(specDoc, { viewColumn: vscode.ViewColumn.Active, preview: false });
    for (const tab of vscode.window.tabGroups.activeTabGroup.tabs) {
      if (tab.input && tab.input.uri && tab.input.uri.fsPath === videoDoc.uri.fsPath) await vscode.window.tabGroups.close(tab);
    }
    const lines = [...Array(specDoc.lineCount).keys()].map((i) => specDoc.lineAt(i).text);
    const h = findFitsFromLines(lines).header;
    if (h >= 0) specEd.revealRange(new vscode.Range(Math.max(0, h - 2), 0, Math.max(0, h - 2), 0), vscode.TextEditorRevealType.AtTop);
    // 3) back to Video.lean
    await vscode.window.showTextDocument(videoDoc, { viewColumn: vscode.ViewColumn.One, preview: false });
  } catch (err) {
    vscode.window.showWarningMessage(`Bad Apple: the layout could not be completed (${err.message}). Please drag the tabs into place.`);
  }
}

function activate(context) {
  status = vscode.window.createStatusBarItem(vscode.StatusBarAlignment.Left, 1000);
  context.subscriptions.push(
    status,
    { dispose: () => { if (hintType) hintType.dispose(); hintType = null; } },
    vscode.commands.registerCommand('badApplePlayer.play', () => play(false)),
    vscode.commands.registerCommand('badApplePlayer.playFromCursor', () => play(true)),
    vscode.commands.registerCommand('badApplePlayer.stop', () => stop('Bad Apple: playback stopped.')),
    vscode.commands.registerCommand('badApplePlayer.next', () => step(1)),
    vscode.commands.registerCommand('badApplePlayer.prev', () => step(-1)),
    vscode.commands.registerCommand('badApplePlayer.layout', () => layout()),
    vscode.commands.registerCommand('badApplePlayer.clearHints', () => clearHints()),
    vscode.commands.registerCommand('badApplePlayer.showFfmpeg', () => {
      const o = cfg();
      const s = speedup(o.intervalMs, o.fps);
      vscode.env.clipboard.writeText(s.ffmpeg);
      vscode.window.showInformationMessage(`Bad Apple: copied the ffmpeg command to the clipboard (${s.factor}× speed-up): ${s.ffmpeg}`);
    }),
  );
}

function deactivate() { if (timer) clearTimeout(timer); }

module.exports = { activate, deactivate };
