"""Builds the nonogram clues of every frame and checks with SAT, in advance, whether the clues alone determine a unique solution.

If there are several solutions, it records a counterexample (another solution), adds a cell where the
counterexample and the original differ as a fixed cell ("given"), and repeats. The final proof is done again
by Lean's bv_decide, so the result here only serves to pick puzzles whose proofs will go through.

Output (puzzles.json): per frame rows, cols, givens, counterexamples, and the block start positions.
"""
import json, sys
from pysat.solvers import Cadical153

W, H = 32, 24

def runs(cells):
    """[(start, length), ...]"""
    out, k = [], 0
    while k < len(cells):
        if cells[k]:
            s = k
            while k < len(cells) and cells[k]:
                k += 1
            out.append((s, k - s))
        else:
            k += 1
    return out

def grid_of(n):
    return [[(n >> (W * i + j)) & 1 for j in range(W)] for i in range(H)]

class Enc:
    def __init__(self):
        self.n = 0
        self.clauses = []
    def var(self):
        self.n += 1
        return self.n

def encode(rows, cols, givens):
    """Encodes the nonogram as CNF.

    The start of block b is represented by ladder variables "start_b ≤ p" (order encoding).
    Block order, gaps and cell coverage then take a number of clauses proportional to
    line length × number of blocks, so even 160×120 stays at a few hundred thousand clauses
    (one variable per position with pairwise exclusion would need millions).
    """
    e = Enc()
    cell = [[e.var() for _ in range(W)] for _ in range(H)]
    TRUE, FALSE = "T", "F"

    def line(vars_, clue):
        L = len(vars_)
        if not clue:
            for v in vars_:
                e.clauses.append([-v])
            return
        m = len(clue)
        lo = [sum(clue[:b]) + b for b in range(m)]
        hi = [L - (sum(clue[b:]) + m - b - 1) for b in range(m)]   # last possible start
        le = [{p: e.var() for p in range(lo[b], hi[b])} for b in range(m)]   # start_b ≤ p

        def LE(b, p):
            if p >= hi[b]:
                return TRUE
            if p < lo[b]:
                return FALSE
            return le[b][p]

        def add(*lits):
            """Adds a clause after folding constants; drops it if some literal is true."""
            out = []
            for x, neg in lits:
                if x == TRUE:
                    if not neg:
                        return
                    continue
                if x == FALSE:
                    if neg:
                        return
                    continue
                out.append(-x if neg else x)
            e.clauses.append(out)

        for b in range(m):
            for p in range(lo[b], hi[b] - 1):            # monotonicity
                add((LE(b, p), True), (LE(b, p + 1), False))
        for b in range(m - 1):                            # start_{b+1} ≥ start_b + l_b + 1
            for p in range(lo[b + 1], hi[b + 1]):
                add((LE(b + 1, p), True), (LE(b, p - clue[b] - 1), False))
        covers = [[] for _ in range(L)]
        for b, l in enumerate(clue):
            for x in range(lo[b], hi[b] + l):
                a, c = LE(b, x), LE(b, x - l)             # block b covers x ⇔ start_b ≤ x ∧ ¬(start_b ≤ x − l)
                add((a, True), (c, False), (vars_[x], False))      # covered ⇒ white
                if a == TRUE and c == FALSE:
                    covers[x].append(TRUE)
                    continue
                cv = e.var()
                add((cv, True), (a, False))
                add((cv, True), (c, True))
                covers[x].append(cv)
        for x in range(L):                                # white ⇒ some block covers it
            if TRUE in covers[x]:
                continue
            e.clauses.append([-vars_[x]] + covers[x])

    for i in range(H):
        line(cell[i], rows[i])
    for j in range(W):
        line([cell[i][j] for i in range(H)], cols[j])
    for idx, b in givens:
        i, j = divmod(idx, W)
        e.clauses.append([cell[i][j] if b else -cell[i][j]])
    return e, cell

def other_solution(rows, cols, givens, g):
    e, cell = encode(rows, cols, givens)
    block = [(-cell[i][j] if g[i][j] else cell[i][j]) for i in range(H) for j in range(W)]
    with Cadical153(bootstrap_with=e.clauses + [block]) as s:
        if not s.solve():
            return None
        m = set(l for l in s.get_model() if l > 0)
        return [[1 if cell[i][j] in m else 0 for j in range(W)] for i in range(H)]

def to_int(g):
    return sum(1 << (W * i + j) for i in range(H) for j in range(W) if g[i][j])

def process(hexframe, per_cex=1, minimize=True):
    n = int(hexframe, 16)
    g = grid_of(n)
    rows = [[l for _, l in runs(g[i])] for i in range(H)]
    cols = [[l for _, l in runs([g[i][j] for i in range(H)])] for j in range(W)]
    givens, cexs = [], []
    e, cell = encode(rows, cols, [])
    block = [(-cell[i][j] if g[i][j] else cell[i][j]) for i in range(H) for j in range(W)]
    lit = lambda gv: cell[gv[0] // W][gv[0] % W] if gv[1] else -cell[gv[0] // W][gv[0] % W]
    # Keep one solver and pass fixed cells only as assumptions
    with Cadical153(bootstrap_with=e.clauses + [block]) as s:
        while s.solve(assumptions=[lit(x) for x in givens]):
            m = set(l for l in s.get_model() if l > 0)
            alt = [[1 if cell[i][j] in m else 0 for j in range(W)] for i in range(H)]
            cexs.append(format(to_int(alt), "x"))
            diff = [(i, j) for i in range(H) for j in range(W) if alt[i][j] != g[i][j]]
            # Fix per_cex cells spread evenly over the cells where counterexample and original differ (1 = the middle one).
            k = max(1, min(per_cex, len(diff)))
            for t in range(k):
                i, j = diff[(2 * t + 1) * len(diff) // (2 * k)]
                givens.append((W * i + j, bool(g[i][j])))
        # Drop fixed cells one at a time and keep only those that are needed
        k = 0
        while minimize and k < len(givens):
            trial = givens[:k] + givens[k + 1:]
            if not s.solve(assumptions=[lit(x) for x in trial]):
                givens = trial
            else:
                k += 1
    row_starts = [[s for s, _ in runs(g[i])] for i in range(H)]
    col_starts = [[s for s, _ in runs([g[i][j] for i in range(H)])] for j in range(W)]
    return {"frame": hexframe, "rows": rows, "cols": cols, "givens": givens,
            "counterexamples": cexs, "row_starts": row_starts, "col_starts": col_starts}

def _init(w, h):
    global W, H
    W, H = w, h

def _work(args):
    f, per_cex, minimize = args
    return process(f, per_cex, minimize)

if __name__ == "__main__":
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("src", nargs="?", default="frames.json")
    ap.add_argument("dst", nargs="?", default="puzzles.json")
    ap.add_argument("--per-cex", type=int, default=1, help="cells to fix per counterexample (faster when larger, but more fixed cells)")
    ap.add_argument("--no-minimize", action="store_true", help="skip removing unneeded fixed cells (saves time at high resolutions)")
    ap.add_argument("--jobs", type=int, default=1, help="frames to process in parallel (up to the number of CPU cores)")
    a = ap.parse_args()
    src, dst = a.src, a.dst
    d = json.load(open(src))
    W, H = d.get("w", W), d.get("h", H)        # the resolution comes from frames.json
    import multiprocessing as mp
    jobs = [(f, a.per_cex, not a.no_minimize) for f in d["frames"]]
    out = []
    with mp.Pool(max(1, a.jobs), initializer=_init, initargs=(W, H)) as pool:
        for k, p in enumerate(pool.imap(_work, jobs, chunksize=1)):
            out.append(p)
            print(f"frame {k:4d}: givens={len(p['givens']):2d} counterexamples={len(p['counterexamples'])}", flush=True)
    json.dump({"fps": d["fps"], "w": W, "h": H, "puzzles": out}, open(dst, "w"))
