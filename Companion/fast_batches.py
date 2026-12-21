"""Plan symmetric Newton certificates. Lean checks every proposed reuse."""
import re
import next_batches as nb

DIRECTIONS = [
    (1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1),
    (-1,-1,0),(-1,1,0),(1,-1,0),(1,1,0),(-1,0,-1),(-1,0,1),
    (1,0,-1),(1,0,1),(0,-1,-1),(0,-1,1),(0,1,-1),(0,1,1)]
OPTIONS = "set_option maxRecDepth 65536\nset_option maxHeartbeats 100000000\n"


def columns(k):
    sites = [(0,1,-1),(0,0,0)]
    for _ in range(k):
        more = [(x+i,y+j,z+h) for x,y,z in sites for i,j,h in DIRECTIONS]
        sites = list(reversed(dict.fromkeys(reversed(sites + more))))
    points = [p for p in sites if p[1] <= p[2]]
    if len(points) != nb.COUNTS[k]:
        raise ValueError("check the shell and direction order")
    return points


def orbit(p):
    x, y, z = p
    return (abs(x), min(y, -z), max(y, -z))


def existing(k, folder=None):
    for path in sorted((folder or nb.SOURCE).glob(f"Chunk{k}From*To*.lean")):
        start, end = map(int, re.fullmatch(r"Chunk\d+From(\d+)To(\d+)",path.stem).groups())
        if not path.with_suffix(".olean").is_file():
            continue
        yield start, end, path.stem


def plan(k, folder=None):
    points = columns(k)
    done = set()
    owner = {}
    for start,end,name in existing(k, folder):
        for i in range(start,end):
            if i in done:
                raise ValueError("overlapping intervals")
            done.add(i)
            owner.setdefault(orbit(points[i]),name)
    first = {}
    for i, p in enumerate(points):
        if i not in done and orbit(p) not in owner:
            first.setdefault(orbit(p),i)
    return points, done, owner, list(first.values())

def source(k, i, end, points, owner):
    uses = sorted({owner[orbit(p)] for p in points[i:end] if orbit(p) in owner})
    imports = "".join(f"import ProofParts.{name}\n" for name in uses)
    return (f"import ProofParts.Quiet{k}\n"+imports+OPTIONS+f"trace_slice {k} {i} {end-i}\n")


def validate(k, start, end, name):
    """Recheck import timestamps and exact generated text on resume."""
    path = nb.SOURCE / (name + ".lean")
    text = path.read_text(encoding="utf-8")
    if text != nb.chunk_source(k, start, end-start):
        head = f"import ProofParts.Quiet{k}\n"
        tail = OPTIONS + f"trace_slice {k} {start} {end-start}\n"
        if not (text.startswith(head) and text.endswith(tail) and re.fullmatch(
                rf"(import ProofParts\.Chunk{k}From\d+To\d+\n)*", text[len(head):-len(tail)])):
            raise SystemExit(f"Unrecognized checked interval {path}")
    nb.build(name, text)


def span(xs, done, owner, i, limit, ceiling):
    """Bound direct arithmetic per job. Reuse-only rows can share startup."""
    new = set()
    j = i
    while j < ceiling and j not in done and j-i < 48:
        key = orbit(xs[j])
        if key not in owner and key not in new:
            if len(new) == limit:
                break
            new.add(key)
        j += 1
    return j


def run(k, size):
    # Shared lower layers have the same names and must be imported once.
    for j in range(5, k+1):
        prev = "Companion.BatchTrace" if j == 5 else f"ProofParts.Quiet{j-1}"
        nb.build(f"Quiet{j}", f"import {prev}\n"
                 + f"import ProofParts.BatchWeights{j}\n" + OPTIONS + f"cache_quiet {j}\n")
    # Validate dependencies in publication order, including reverse batches.
    seen = set()
    while True:
        entries = sorted(existing(k), key=lambda t:
                         (nb.SOURCE / (t[2]+".olean")).stat().st_mtime_ns)
        for a, b, name in entries:
            if name not in seen:
                validate(k, a, b, name)
                seen.add(name)
        xs, done, owner, missing = plan(k)
        if len(done) != sum(b-a for a,b,_ in entries):
            continue
        if len(done) == len(xs):
            return
        i = next(j for j in range(len(xs)) if j not in done)
        j = span(xs, done, owner, i, size, len(xs))
        # The reverse worker keeps a six-batch buffer behind our logged
        # frontier. Avoid crossing a job already in progress near the join.
        j = min(j, i + size*5)
        nb.progress(f"radius {k} covered {len(done)}/{len(xs)}, "
                    f"{len(missing)} independent checks remain")
        while True:
            name = f"Chunk{k}From{i}To{j}"
            try:
                nb.build(name, source(k, i, j, xs, owner))
                seen.add(name)
                break
            except nb.MemoryLimit:
                if j == i+1:
                    raise
                j = i + (j-i)//2
