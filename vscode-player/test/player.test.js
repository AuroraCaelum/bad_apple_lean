const test = require('node:test');
const assert = require('node:assert');
const fs = require('node:fs');
const path = require('node:path');
const {
  findSteps, buildTimeline, speedup, neighborStep, findFitsFromLines, hintTexts, hintMargins,
} = require('../player');

const root = path.join(__dirname, '../..');
const video = fs.readFileSync(process.env.VIDEO_LEAN || path.join(root, 'BadApple/Video.lean'), 'utf8').split('\n');
const spec = fs.readFileSync(path.join(root, 'BadApple/Nonogram.lean'), 'utf8').split('\n');
const N = Number(process.env.FRAMES || JSON.parse(fs.readFileSync(path.join(root, 'frames.json'), 'utf8')).frames.length);

test('finds the theorem line, play lines, clue presence and the #print axioms line in Video.lean', () => {
  const f = findSteps(video);
  assert.match(video[f.theoremLine], /^theorem bad_apple : Plays c0+ := by/);
  assert.strictEqual(f.playLines.length, N + 1);
  assert.ok(f.playLines.every((l) => /^\s*play\b/.test(video[l])));
  assert.strictEqual(f.playLines[0], f.theoremLine + 1);
  assert.strictEqual(f.hasArgs.filter(Boolean).length, N);
  assert.strictEqual(f.hasArgs[N], false);
  assert.strictEqual(f.labels[0], '0'.repeat(f.labels[0].length));
  assert.strictEqual(Number(f.labels[N - 1]), N - 1);
  assert.match(video[f.axiomsLine], /^#print axioms bad_apple/);
});

test('timeline: frames before play, the final play at line end, axioms last', () => {
  const f = findSteps(video);
  const o = { intervalMs: 300, leadInMs: 3000, endHoldFrames: 10, axiomsHoldFrames: 25 };
  const tl = buildTimeline(f, o);
  assert.deepStrictEqual(tl[0], { at: 0, line: f.theoremLine, pos: 'end', frame: 0, label: null, kind: 'start' });
  assert.strictEqual(tl[1].at, 3000);
  assert.strictEqual(tl[1].pos, 'start');
  assert.strictEqual(tl[1].label, f.labels[0]);
  assert.strictEqual(tl[2].at - tl[1].at, 300);
  const frames = tl.filter((s) => s.kind === 'frame');
  assert.strictEqual(frames.length, N);
  assert.ok(frames.every((s) => s.pos === 'start' && s.label));
  const last = tl.find((s) => s.kind === 'last');
  assert.strictEqual(last.line, f.playLines[N]);
  assert.strictEqual(last.pos, 'end');
  const ax = tl.find((s) => s.kind === 'axioms');
  assert.strictEqual(ax.at - last.at, 10 * 300);
  assert.strictEqual(tl[tl.length - 1].at - ax.at, 25 * 300);
});

test('playing from the cursor skips the lead-in', () => {
  const f = findSteps(video);
  const tl = buildTimeline(f, { intervalMs: 100, leadInMs: 3000, endHoldFrames: 1, axiomsHoldFrames: 0 }, N - 5);
  assert.strictEqual(tl[0].at, 0);
  assert.strictEqual(tl[0].line, f.playLines[N - 5]);
  assert.strictEqual(tl.length, 6 + 1);
});

test('speed-up factor and ffmpeg command', () => {
  const s = speedup(300, 15);
  assert.strictEqual(s.factor, 4.5);
  assert.match(s.ffmpeg, /setpts=PTS\/4\.5/);
  assert.match(s.ffmpeg, /-r 15/);
});

test('next/previous frame (a cursor on a clue line counts as its play)', () => {
  const f = findSteps(video);
  assert.strictEqual(neighborStep(f, f.theoremLine, 1), f.playLines[0]);
  assert.strictEqual(neighborStep(f, f.playLines[10], -1), f.playLines[9]);
  assert.strictEqual(neighborStep(f, f.playLines[10] + 1, -1), f.playLines[9]);
  assert.strictEqual(neighborStep(f, f.playLines[10] + 1, 1), f.playLines[11]);
  assert.strictEqual(neighborStep(f, f.playLines[N], 1), f.axiomsLine);
  assert.strictEqual(neighborStep(f, f.axiomsLine, 1), -1);
});

test('skips clue lines, blank lines and comments between plays, and stops at another command', () => {
  const lines = ['theorem t : Plays c0 := by', '  play  -- 0000', '    rows [[1]]', '    cols [[1]]', '',
    '  -- note', '  play', 'example : True := trivial', '  play'];
  const f = findSteps(lines);
  assert.deepStrictEqual(f.playLines, [1, 6]);
  assert.deepStrictEqual(f.hasArgs, [true, false]);
  assert.deepStrictEqual(f.labels, ['0000', null]);
  assert.strictEqual(f.axiomsLine, -1);
});

test('finds the five FitsFrom lines in Nonogram.lean (not the FitsFromK ones)', () => {
  const w = findFitsFromLines(spec);
  assert.match(spec[w.header], /^def FitsFrom \(w/);
  assert.match(spec[w.nil], /\[\],.*r = 0/);
  assert.match(spec[w.exists], /∃ s : BitVec 8/);
  assert.match(spec[w.white], /r &&& blk/);
  assert.match(spec[w.rec], /^\s*FitsFrom w ls/);
  const k = spec.findIndex((t) => /^def FitsFromK/.test(t));
  assert.ok(Object.values(w).every((l) => l >= 0 && l < k));
});

test('number hints show the real values, padded to the clip-wide digit count so they do not jump', () => {
  const range = { blocks: [0, 2310], white: [0, 19200], empty: [0, 280], longest: [0, 12], lrat: [4529, 373268], ms: [449, 255307] };
  const t = hintTexts({ blocks: 312, white: 9814, empty: 7, longest: 3, lrat: 12906, ms: 845 }, range);
  const plain = (x) => x.replace(/ /g, ' ');
  assert.strictEqual(plain(t.exists), '  312 blocks');
  assert.strictEqual(plain(t.white), ' 9,814 white cells');
  assert.strictEqual(plain(t.nil), '  7 empty lines');
  assert.strictEqual(plain(t.rec), 'longest clue:  3 blocks');
  assert.strictEqual(plain(t.header), 'LRAT  12,906 steps ·   0.8 s');
  const big = hintTexts({ blocks: 2310, white: 19200, empty: 280, longest: 12, lrat: 373268, ms: 255307 }, range);
  for (const k of Object.keys(t)) assert.strictEqual(t[k].length, big[k].length, k);
  // no proof record gives a dash; formats can be changed or emptied to hide a line
  const u = hintTexts({ blocks: 5 }, {}, { exists: '{blocks} blocks', header: 'LRAT {lrat}', nil: '' });
  assert.deepStrictEqual(u, { exists: '5 blocks', header: 'LRAT –' });
});

test('hint alignment: all five hints start at the same column', () => {
  const w = findFitsFromLines(spec);
  const m = hintMargins(spec, w, true);
  const starts = Object.entries(m).map(([k, g]) => spec[w[k]].length + g);
  assert.strictEqual(new Set(starts).size, 1);
  const loose = hintMargins(spec, w, false);
  assert.ok(Object.values(loose).every((g) => g === 2));
});
