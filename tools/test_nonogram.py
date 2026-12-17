"""Compares the SAT encoding of nonogram.py with exhaustive search (by default all 65,536 4×4 grids, about 15 s)."""
import sys
import itertools, collections
import nonogram as N

def check(w, h):
    N.W, N.H = w, h
    groups = collections.Counter()
    clue_of = {}
    for n in range(1 << (w * h)):
        g = [[(n >> (w * i + j)) & 1 for j in range(w)] for i in range(h)]
        rows = tuple(tuple(l for _, l in N.runs(g[i])) for i in range(h))
        cols = tuple(tuple(l for _, l in N.runs([g[i][j] for i in range(h)])) for j in range(w))
        groups[(rows, cols)] += 1
        clue_of[n] = (rows, cols, g)
    bad = 0
    for n, (rows, cols, g) in clue_of.items():
        unique_true = groups[(rows, cols)] == 1
        unique_sat = N.other_solution([list(r) for r in rows], [list(c) for c in cols], [], g) is None
        if unique_true != unique_sat:
            bad += 1
    return len(clue_of), bad

if __name__ == "__main__":
    w, h = (int(sys.argv[1]), int(sys.argv[2])) if len(sys.argv) > 2 else (4, 4)
    total, bad = check(w, h)
    print(f"{w}×{h}: {bad} of {total} grids where exhaustive search and SAT disagree")
    assert bad == 0
