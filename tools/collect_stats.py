"""Collects the per-frame numbers that the player extension shows at the end of the FitsFrom lines,
and writes badapple-stats.json.

  Computed directly from the clues (puzzles.json)
    blocks   total number of blocks in the row and column clues   → Nonogram.lean `∃ s : BitVec 8, …` line
    white    number of white cells                                → `r &&& blk … = blk …` line
    empty    number of lines (rows + columns) with an empty clue  → `| [], _, r => r = 0` line
    longest  block count of the longest clue (recursion depth)    → `FitsFrom w ls (…)` line
  Recorded while proving (.lake/badapple-stats/NNNN.json, written when the Proofs modules are built)
    lrat     LRAT proof steps (after trimming)                    → `def FitsFrom` header line
    ms       uniqueness proof time (milliseconds)                 → `def FitsFrom` header line

The extension uses the raw values and the range (minimum and maximum over the clip, for digit padding).
norm holds values normalized to 0..1 for reference (log scale for lrat and ms).

Usage:  python3 tools/collect_stats.py [puzzles.json] [.lake/badapple-stats] [badapple-stats.json]
"""
import glob, json, math, os, sys

LOG = {"lrat", "ms"}


def frame_metrics(p):
    clues = p["rows"] + p["cols"]
    return {
        "blocks": sum(len(c) for c in clues),
        "white": bin(int(p["frame"], 16)).count("1"),
        "empty": sum(1 for c in clues if not c),
        "longest": max((len(c) for c in clues), default=0),
        "givens": len(p.get("givens") or []),
    }


def normalize(values, log):
    xs = [v for v in values if v is not None]
    if not xs:
        return [None] * len(values)
    f = (lambda x: math.log(max(x, 1))) if log else (lambda x: x)
    lo, hi = f(min(xs)), f(max(xs))
    span = hi - lo
    return [None if v is None else (0.0 if span == 0 else round((f(v) - lo) / span, 4)) for v in values]


def main(puzzles="puzzles.json", stats_dir=".lake/badapple-stats", out="badapple-stats.json"):
    d = json.load(open(puzzles))
    ps = d["puzzles"]
    n = len(ps)
    D = max(4, len(str(n)))
    labels = [f"{k:0{D}d}" for k in range(n)]
    raw = [frame_metrics(p) for p in ps]
    proved = {}
    for f in glob.glob(os.path.join(stats_dir, "*.json")):
        j = json.load(open(f))
        proved[j["frame"]] = j
    for lab, r in zip(labels, raw):
        j = proved.get(lab, {})
        r["lrat"] = j.get("lrat_after")
        r["ms"] = j.get("total_ms")
    metrics = ["blocks", "white", "empty", "longest", "lrat", "ms"]
    norm = {m: normalize([r[m] for r in raw], m in LOG) for m in metrics}
    frames = {lab: {"raw": raw[k], "norm": {m: norm[m][k] for m in metrics}} for k, lab in enumerate(labels)}
    rng = {m: [min((r[m] for r in raw if r[m] is not None), default=None),
               max((r[m] for r in raw if r[m] is not None), default=None)] for m in metrics}
    json.dump({"w": d["w"], "h": d["h"], "fps": d["fps"], "metrics": metrics, "log": sorted(LOG),
               "range": rng, "frames": frames}, open(out, "w"), ensure_ascii=False)
    have = sum(1 for r in raw if r["lrat"] is not None)
    print(f"{out}: {n} frames, proof stats for {have} frames")
    for m in metrics:
        print(f"  {m:8s} {rng[m][0]} ~ {rng[m][1]}")


if __name__ == "__main__":
    main(*sys.argv[1:4])
