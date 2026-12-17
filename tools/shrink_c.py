"""Empties the generated C files of finished proof modules to save disk space.

Lake writes a .c file next to the .olean of every module. The proof modules (BadApple/Proofs/Pxxx)
never need their C code, but at high resolutions those files are more than half as large as the
.olean files (see "Resolution estimates" in the README). Lake only checks that the .c file exists,
so emptying it frees the space without triggering a rebuild. Never delete the files: a missing .c
makes Lake prove the whole chunk again.

A module counts as finished once its .trace file is at least as new as its .c file.

Usage:
  python3 tools/shrink_c.py              # once
  python3 tools/shrink_c.py --watch 300  # every 300 s while `lake build` runs (Ctrl+C to stop)
"""
import argparse, glob, os, time


def shrink(root):
    ir = os.path.join(root, ".lake", "build", "ir", "BadApple", "Proofs")
    lib = os.path.join(root, ".lake", "build", "lib", "lean", "BadApple", "Proofs")
    count, freed = 0, 0
    for c in glob.glob(os.path.join(ir, "P*.c")):
        size = os.path.getsize(c)
        if size == 0:
            continue
        name = os.path.splitext(os.path.basename(c))[0]
        trace = os.path.join(lib, name + ".trace")
        # No trace yet, or the .c is newer than the trace: the module is still being built.
        if not os.path.exists(trace) or os.path.getmtime(trace) < os.path.getmtime(c):
            continue
        open(c, "w").close()
        count += 1
        freed += size
    return count, freed


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("root", nargs="?", default=".", help="project folder (default: current folder)")
    ap.add_argument("--watch", type=int, metavar="SECONDS", help="repeat every SECONDS seconds")
    a = ap.parse_args()
    while True:
        count, freed = shrink(a.root)
        stamp = time.strftime("%H:%M:%S")
        print(f"[{stamp}] emptied {count} C files, freed {freed / 1e9:.2f} GB", flush=True)
        if not a.watch:
            break
        time.sleep(a.watch)


if __name__ == "__main__":
    main()
