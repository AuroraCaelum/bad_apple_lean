"""Extracts black-and-white frames from a video file you have.

Usage:
  python3 extract_frames.py badapple.mp4 -o frames.json                                 # whole video, 128×96, 30 fps
  python3 extract_frames.py badapple.mp4 --width 64 --height 48 --start 30 --seconds 10
  python3 extract_frames.py badapple.mp4 --width 64 --height 48 --times 6,54.5,63 -o pick.json   # only the given times

Output: {"fps", "w", "h", "frames"}, one hex string per frame. Bit (W*i + j) is row i, column j (1 = white).
"""
import argparse, json, subprocess
import numpy as np


def to_hex(img, w, h, threshold):
    n = 0
    for i in range(h):
        for j in range(w):
            if img[i, j] >= threshold:
                n |= 1 << (w * i + j)
    return format(n, "x")


def grab(video, args, w, h):
    return subprocess.run(["ffmpeg", "-v", "error", *args, "-i", video,
                           "-vf", f"scale={w}:{h}:flags=area", "-pix_fmt", "gray", "-f", "rawvideo", "-"],
                          check=True, capture_output=True).stdout


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("video")
    ap.add_argument("--width", type=int, default=128)
    ap.add_argument("--height", type=int, default=96)
    ap.add_argument("--start", type=float, default=0.0)
    ap.add_argument("--seconds", type=float, help="length in seconds (default: to the end of the video)")
    ap.add_argument("--fps", type=int, default=30)
    ap.add_argument("--times", help="comma-separated times in seconds; if given, only the frames at those times are extracted")
    ap.add_argument("--threshold", type=int, default=128)
    ap.add_argument("-o", "--out", default="frames.json")
    a = ap.parse_args()
    w, h = a.width, a.height
    assert h % 2 == 0, "The height must be even."
    if a.times:
        imgs = []
        for t in a.times.split(","):
            raw = grab(a.video, ["-ss", t.strip()], w, h)
            imgs.append(np.frombuffer(raw, np.uint8)[: w * h].reshape(h, w))
    else:
        length = ["-t", str(a.seconds)] if a.seconds is not None else []
        raw = subprocess.run(["ffmpeg", "-v", "error", "-ss", str(a.start), *length, "-i", a.video,
                              "-vf", f"fps={a.fps},scale={w}:{h}:flags=area", "-pix_fmt", "gray",
                              "-f", "rawvideo", "-"], check=True, capture_output=True).stdout
        imgs = np.frombuffer(raw, np.uint8).reshape(-1, h, w)
    frames = [to_hex(img, w, h, a.threshold) for img in imgs]
    json.dump({"fps": a.fps, "w": w, "h": h, "frames": frames}, open(a.out, "w"))
    print(f"{len(frames)} frames ({w}×{h}) -> {a.out}")


if __name__ == "__main__":
    main()
