'use strict';
// Pure logic with no VS Code API dependency: finding the lines to play, the timeline, and the FitsFrom number hints

const THEOREM_RE = /^\s*(theorem|lemma|example)\b.*\bPlays\b/;
const PLAY_RE = /^\s*play\b/;
const ARG_RE = /^\s+(rows|cols|givens)\b/;   // clue lines written under a play
const AXIOMS_RE = /^\s*#print\s+axioms\b/;
const SKIP_RE = /^\s*(--.*)?$/;              // blank lines and comment-only lines
const LABEL_RE = /--\s*(\d+)\s*$/;

/**
 * Finds the lines to play in a document, given as an array of lines.
 * @param {string[]} lines
 * @returns {{theoremLine:number, playLines:number[], labels:(string|null)[], hasArgs:boolean[], axiomsLine:number}}
 *   Missing items are -1 or empty arrays. labels holds the number string of `play  -- 0019`.
 */
function findSteps(lines) {
  const theoremLine = lines.findIndex((t) => THEOREM_RE.test(t));
  const playLines = [];
  const labels = [];
  const hasArgs = [];
  let axiomsLine = -1;
  if (theoremLine < 0) return { theoremLine, playLines, labels, hasArgs, axiomsLine };
  let i = theoremLine + 1;
  for (; i < lines.length; i++) {
    if (PLAY_RE.test(lines[i])) {
      playLines.push(i);
      const m = LABEL_RE.exec(lines[i]);
      labels.push(m ? m[1] : null);
      hasArgs.push(i + 1 < lines.length && ARG_RE.test(lines[i + 1]));
    } else if (ARG_RE.test(lines[i]) || SKIP_RE.test(lines[i])) continue;
    else break;
  }
  for (; i < lines.length; i++) {
    if (AXIOMS_RE.test(lines[i])) { axiomsLine = i; break; }
  }
  return { theoremLine, playLines, labels, hasArgs, axiomsLine };
}

/**
 * Playback timeline. Each item means "at `at` ms after the start, move the cursor to line `line`".
 * pos 'start' puts the cursor right before `play`: Lean shows the goal *before* a tactic only at the
 * tactic's start position, so this way the infoview's goal and nonogram board belong to the same frame
 * as the clues written right below. The final `play` without clues gets the line end ('end') to show "No goals".
 * The hold times on the last frame and on the axioms list are given in output video frames, so the
 * proportions survive speeding up the recording.
 */
function buildTimeline(found, opts, startIndex = 0) {
  const { intervalMs, leadInMs, endHoldFrames, axiomsHoldFrames } = opts;
  const out = [];
  let t = 0;
  if (startIndex === 0) {
    out.push({ at: 0, line: found.theoremLine, pos: 'end', frame: 0, label: null, kind: 'start' });
    t = leadInMs;
  }
  const plays = found.playLines;
  const nFrames = found.hasArgs.filter(Boolean).length;
  for (let k = startIndex; k < plays.length; k++) {
    const isFrame = found.hasArgs[k];
    out.push({
      at: t, line: plays[k], pos: isFrame ? 'start' : 'end',
      frame: isFrame ? k + 1 : nFrames, label: isFrame ? found.labels[k] : null,
      kind: isFrame ? 'frame' : 'last',
    });
    t += intervalMs;
  }
  t += Math.max(0, endHoldFrames - 1) * intervalMs;
  if (found.axiomsLine >= 0 && axiomsHoldFrames > 0) {
    out.push({ at: t, line: found.axiomsLine, pos: 'end', frame: nFrames, label: null, kind: 'axioms' });
    t += axiomsHoldFrames * intervalMs;
  }
  out.push({ at: t, line: -1, pos: 'end', frame: nFrames, label: null, kind: 'done' });
  return out;
}

/** Speed-up factor and ffmpeg command that turn the recording into the target fps */
function speedup(intervalMs, fps) {
  const factor = (intervalMs * fps) / 1000;
  const f = Number(factor.toFixed(4));
  return {
    factor: f,
    ffmpeg: `ffmpeg -i recording.mov -vf "setpts=PTS/${f}" -r ${fps} -an badapple.mp4`,
  };
}

/** Finds the next (or previous) step from the cursor line. On a clue line, its play line counts as the current one. */
function neighborStep(found, cursorLine, dir) {
  const all = [found.theoremLine, ...found.playLines].filter((l) => l >= 0);
  if (found.axiomsLine >= 0) all.push(found.axiomsLine);
  if (dir > 0) return all.find((l) => l > cursorLine) ?? -1;
  let cur = cursorLine;
  const owner = [...found.playLines].reverse().find((l) => l <= cursorLine);
  if (owner !== undefined && owner < cursorLine && cursorLine < (found.playLines.find((l) => l > owner) ?? Infinity)) cur = owner;
  for (let i = all.length - 1; i >= 0; i--) if (all[i] < cur) return all[i];
  return -1;
}

/* ---------- Number hints on the FitsFrom lines ---------- */

/** The lines of the FitsFrom definition in Nonogram.lean that get number hints; -1 when not found */
function findFitsFromLines(lines) {
  const header = lines.findIndex((t) => /^\s*def\s+FitsFrom\b/.test(t));
  const res = { header, nil: -1, exists: -1, white: -1, rec: -1 };
  if (header < 0) return res;
  for (let i = header + 1; i < lines.length && lines[i].trim() !== ''; i++) {
    const t = lines[i];
    if (res.nil < 0 && /\|\s*\[\]\s*,.*=>\s*r\s*=\s*0/.test(t)) res.nil = i;
    else if (res.exists < 0 && /∃\s*s\s*:\s*BitVec/.test(t)) res.exists = i;
    else if (res.white < 0 && /r\s*&&&\s*blk/.test(t)) res.white = i;
    else if (res.rec < 0 && /^\s*FitsFrom\s+\w+\s+ls\b/.test(t)) res.rec = i;
  }
  return res;
}

/** Default hint text per line. {name} is replaced with that frame's value. */
const DEFAULT_HINTS = {
  header: 'LRAT {lrat} steps · {ms} s',
  nil: '{empty} empty lines',
  exists: '{blocks} blocks',
  white: '{white} white cells',
  rec: 'longest clue: {longest} blocks',
};

const NBSP = ' ';

/** Formats one value: ms as seconds with one decimal, everything else with thousands separators. */
function formatValue(name, v) {
  if (v === undefined || v === null) return '–';
  if (name === 'ms') return (v / 1000).toFixed(1);
  return Math.round(v).toLocaleString('en-US');
}

/**
 * Builds the hint text of every line from one frame's values (raw).
 * Numbers are left-padded to the digit count of the clip-wide range, so the text does not jump between frames.
 * @param {Object<string, number>} raw  values of this frame
 * @param {Object<string, [number, number]>} range  [min, max] per value
 * @param {Object<string, string>} formats  line name → format (shaped like DEFAULT_HINTS)
 */
function hintTexts(raw, range = {}, formats = DEFAULT_HINTS) {
  const out = {};
  for (const [line, fmt] of Object.entries(formats)) {
    if (!fmt) continue;
    out[line] = fmt.replace(/\{(\w+)\}/g, (_, name) => {
      const s = formatValue(name, raw ? raw[name] : null);
      const r = range[name];
      const width = r ? Math.max(formatValue(name, r[0]).length, formatValue(name, r[1]).length) : s.length;
      return NBSP.repeat(Math.max(0, width - s.length)) + s;
    });
  }
  return out;
}

/** Left margin (in characters) of each hint. With align, all five hints start at the same column. */
function hintMargins(lines, where, align = true, gap = 2) {
  const used = Object.entries(where).filter(([, l]) => l >= 0);
  const col = Math.max(0, ...used.map(([, l]) => lines[l].length));
  const out = {};
  for (const [name, l] of used) out[name] = (align ? col - lines[l].length : 0) + gap;
  return out;
}

module.exports = {
  findSteps, buildTimeline, speedup, neighborStep,
  findFitsFromLines, hintTexts, hintMargins, formatValue, DEFAULT_HINTS,
};
