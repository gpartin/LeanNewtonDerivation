"""Optional Windows helper for the default next_batches.py --through-eight run.

Use a second kernel on disjoint intervals. The forward job alone assembles.
"""
import ctypes
import os
from pathlib import Path
import re
import shutil
import time

import next_batches as nb
import fast_batches

MAIN = nb.TEMP
DEST = nb.SOURCE
SIDE = MAIN / "reverse"
GIB = 2**30


def available():
    # MEMORYSTATUSEX: length/load, total/available physical, total/available commit.
    b = (ctypes.c_uint64 * 8)()
    b[0] = ctypes.sizeof(b)
    if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(b)):
        raise ctypes.WinError()
    return b[2] >= 7*GIB and b[4] >= 9.5*GIB and shutil.disk_usage(MAIN).free >= 6*GIB


def frontier(k):
    log = (MAIN / "progress.log").read_text(encoding="utf-8")
    marks = re.findall(rf"(?:starting|checked) Chunk{k}From\d+To(\d+)", log)
    return max(map(int, marks), default=0)


def unclaimed(k, i, size):
    # Leave several entire batches to the running job, including retries.
    if i < frontier(k) + 6*size:
        return False
    for folder in (DEST, MAIN / "ProofParts"):
        for path in folder.glob(f"Chunk{k}From*To*.*lean"):
            a, b = map(int, path.stem.split("From")[1].split("To"))
            if a < i+size and b > i:
                return False
    return True


def work(k, size):
    for i in reversed(range(0, nb.COUNTS[k], size)):
        n = min(size, nb.COUNTS[k]-i)
        name = f"Chunk{k}From{i}To{i+n}"
        if not unclaimed(k, i, size):
            continue
        if not available():
            nb.progress(f"waiting for memory or disk before {name}")
            while not available():
                time.sleep(30)
        if not unclaimed(k, i, size):
            continue
        nb.configure()
        xs, _, owner, _ = fast_batches.plan(k, DEST)
        src = fast_batches.source(k, i, i+n, xs, owner)
        deps = [DEST / (mod+".olean") for mod in re.findall(
            r"^import ProofParts\.(\w+)", src, re.M)]
        stamp = [p.stat().st_mtime_ns for p in deps]
        try:
            nb.build(name, src, memory_mb=4800)
        except nb.MemoryLimit:
            nb.progress(f"leaving {name} to the forward worker")
            continue
        if stamp != [p.stat().st_mtime_ns for p in deps]:
            raise SystemExit("Dependencies changed during check")
        if not unclaimed(k, i, size):
            nb.progress(f"keeping {name} private, forward worker is close")
            continue
        # Same-volume Windows rename fails on collision. Publish source last.
        for suffix in (".olean", ".lean"):
            filename = name + suffix
            os.rename(nb.SOURCE / filename, DEST / filename)
        nb.progress(f"published {name} to local checked cache")


def main():
    if os.name != "nt":
        raise SystemExit("This helper requires Windows no-replace rename semantics")
    import msvcrt
    nb.TEMP = SIDE
    nb.SOURCE = SIDE / "ready" / "ProofParts"
    SIDE.mkdir(parents=True, exist_ok=True)
    with (SIDE / "worker.lock").open("a+b") as lock:
        lock.seek(0)
        msvcrt.locking(lock.fileno(), msvcrt.LK_NBLCK, 1)
        for k, size in [(5, 6), (6, 3)]:
            if (DEST / f"Through{k+2}.olean").exists():
                continue
            nb.progress(f"waiting for forward job at radius {k}")
            while not (frontier(k) and (DEST / f"Quiet{k}.olean").exists()):
                time.sleep(60)
            work(k, size)
            nb.progress(f"finished assisting radius {k}")


if __name__ == "__main__":
    main()
