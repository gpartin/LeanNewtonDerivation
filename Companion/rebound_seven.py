"""Recover exact two-step contraction proofs from verified radius-five chunks.

The Lean kernel checks both equalities, the integer inequalities, every mirror,
the full list of 568 columns, and the transfer to the joint launch. Python only
schedules imports and writes staged proof sources. No sampled dynamics.
"""
import argparse
import ctypes
import os
from pathlib import Path
import shutil
import time
import next_batches as nb
import fast_batches as fb

HEADER = "import Companion.SevenReplay\n"
OPTIONS = "set_option maxRecDepth 65536\nset_option maxHeartbeats 1000000000\n"


def wait_for_room():
    if os.name != "nt":
        return
    for _ in range(1200):
        m = (ctypes.c_uint64 * 8)()
        m[0] = 64
        if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(m)):
            raise SystemExit("could not check free memory")
        if m[2] > 6.1 * 2**30 and m[4] > 7.5 * 2**30 and shutil.disk_usage(nb.ROOT).free > 5 * 2**30:
            return
        time.sleep(5)
    raise SystemExit("not enough memory or disk")


def check(name, src):
    if not (nb.SOURCE / (name + ".olean")).exists():
        wait_for_room()
    nb.build(name, src, memory_mb=6500)


def part(a, b, imports, direct):
    name = f"Rebound{a}To{b}"
    head = HEADER + "".join(f"import ProofParts.{p}\n" for p in imports)
    picks = [i for i in direct if a <= i < b]
    if not picks:
        return []
    text = head + OPTIONS + "".join(f"pay_saved {i} {i+1}\n" for i in picks)
    try:
        check(name, text)
        return [name]
    except nb.MemoryLimit:
        if b == a + 1:
            raise
        mid = (a + b)//2
        return part(a, mid, imports, direct) + part(mid, b, imports, direct)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--first", type=int, default=0)
    parser.add_argument("--end", type=int, default=568)
    parser.add_argument("--assemble", action="store_true")
    args = parser.parse_args()
    nb.configure()
    entries = sorted(fb.existing(5))
    points = fb.columns(5)
    chosen = set()
    groups = []
    # Keep one representative of each orbit from the earlier bounded batches.
    # Later traced chunks already contain only their independent declarations.
    bounded = []
    direct = []
    for a, b, name in entries:
        src = (nb.SOURCE / (name + ".lean")).read_text(encoding="utf8")
        if "bounded_slice " in src:
            for i in range(a,b):
                key = fb.orbit(points[i])
                if key not in chosen:
                    chosen.add(key)
                    direct.append(i)
            bounded.append((a,b,name))
        else:
            groups.append((a,b,[(a,b,name)],list(range(a,b))))
    for start in range(0,len(bounded),6):
        chunk = bounded[start:start+6]
        a,b=chunk[0][0],chunk[-1][1]
        picks=[i for x,y,_ in chunk for i in direct if x <= i < y]
        groups.append((a,b,chunk,picks))
    parts = []
    seen = set()
    for a, b, chunk, picks in sorted(groups):
        if a < args.first or b > args.end:
            continue
        for x,y,name in chunk:
            if seen.intersection(range(x, y)):
                raise SystemExit("overlap")
            seen.update(range(x, y))
            fb.validate(5, x, y, name)
        parts.extend(part(a, b, [s[2] for s in chunk], picks))
        print("processed original ranges", len(seen), "of 568", flush=True)
    if not args.assemble:
        return
    if seen != set(range(568)):
        raise SystemExit("unfinished original endpoints, rerun once they are available")
    imports = "".join(f"import ProofParts.{p}\n" for p in parts)
    text = HEADER + "import Companion.SevenJoint\n" + imports + OPTIONS + (Path(__file__).parent / "Seventh.lean.in").read_text(encoding="utf8")
    check("ReboundSeven", text)


if __name__ == "__main__":
    main()
