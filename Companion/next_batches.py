"""Generate and kernel-check additional intervals without trusting arithmetic from Python.

Run after the owner audit with python -B Companion/next_batches.py 4 12 313.
Checked extensions stay under .lake/next-kernel/checked until full assembly.
Completed certificates are ordinary Lean modules. Only retain a new source
when its kernel job exits successfully. Use a separate .lake directory for
pending source and objects to keep unfinished rows out of the owner audit.
"""
import argparse
import json
import hashlib
import re
from pathlib import Path
import subprocess
import sys
import os
import shutil
import time

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / ".lake/build/lib/lean"
TEMP = ROOT / ".lake/next-kernel"
SOURCE = TEMP / "checked" / "ProofParts"
LIB = TEMP / "checked"
COUNTS = {3: 148, 4: 313, 5: 568, 6: 935}


def progress(message):
    TEMP.mkdir(parents=True, exist_ok=True)
    with (TEMP / "progress.log").open("a", encoding="utf-8") as log:
        print(time.strftime("%Y-%m-%d %H:%M:%S"), message, file=log)
    print(message, flush=True)


def compress_new_object(path):
    """Transparent NTFS compression only on newly built, unpublished caches."""
    if os.name != "nt" or path.stat().st_size < 1024**2:
        return
    tool = Path(os.environ["SystemRoot"]) / "System32" / "compact.exe"
    if not tool.is_file():
        return

    def digest():
        h = hashlib.sha256()
        with path.open("rb") as stream:
            for part in iter(lambda: stream.read(1024**2), b""):
                h.update(part)
        return h.digest()

    before = digest()
    status = subprocess.run([str(tool), "/C", "/Q", str(path)], capture_output=True)
    if digest() != before:
        raise SystemExit(f"Changed object bytes after compression: {path}")
    if status.returncode:
        progress(f"NTFS compression unavailable for {path.name}")


class MemoryLimit(RuntimeError):
    """Only resource failures may retry the same proof in smaller pieces."""


def build(name, source, *, memory_mb=7000):
    SOURCE.mkdir(parents=True, exist_ok=True)
    path = SOURCE / (name + ".lean")
    obj = SOURCE / (name + ".olean")
    if path.exists() and path.read_text(encoding="utf-8") != source:
        raise SystemExit(f"Conflicting source {path}")
    # Resume only from a matching proof and unchanged verified dependencies.
    if obj.exists() and path.exists() and obj.stat().st_mtime_ns >= path.stat().st_mtime_ns:
        deps = [(LIB if ns == "ProofParts" else OUT) / ns / (mod + ".olean")
                for ns, mod in re.findall(r"^import (\w+)\.(\w+)", source, re.M)]
        if deps and all(dep.is_file() and dep.stat().st_mtime_ns <= obj.stat().st_mtime_ns
                        for dep in deps):
            print("reuse", name, flush=True)
            return
    if shutil.disk_usage(ROOT).free < 5 * 1024**3:
        raise SystemExit("Less than 5 GiB available for checked artifacts")
    # Never use a pending object as an input to another check.
    folder = TEMP / "ProofParts"
    folder.mkdir(parents=True, exist_ok=True)
    src = folder / path.name
    target = folder / obj.name
    src.write_text(source, encoding="utf-8", newline="\n")
    log = TEMP / (name + ".log")
    progress(f"starting {name} pid={os.getpid()}")
    start = time.monotonic()
    with log.open("w", encoding="utf-8") as f:
        status = subprocess.run(
            ["lean", "-j1", "-s262144", f"-M{memory_mb}", "-DwarningAsError=true",
             "-o", str(target), "ProofParts/" + path.name],
            cwd=TEMP, stdout=f, stderr=subprocess.STDOUT, check=False)
    if status.returncode:
        progress(f"failed {name} exit={status.returncode} log={log}")
        if "excessive memory consumption" in log.read_text(encoding="utf-8", errors="replace"):
            raise MemoryLimit(name)
        raise SystemExit(f"Failed {name}, see {log}")
    if not target.is_file() or not target.stat().st_size:
        raise SystemExit(f"Missing kernel object {target}")
    compress_new_object(target)
    if not path.exists():
        shutil.copy2(src, path)
    os.replace(target, obj)
    message = f"checked {name} {time.monotonic() - start:.1f}s"
    progress(message)


def assemble(k):
    """The list checks are construction aids. finish_rows proves coverage."""
    if k < 4:
        raise SystemExit("Radius three is in the owner proof")
    owner = "Companion" if k == 4 else "ProofParts"
    imports = [f"import {owner}.Through{k+1}"]
    i = 0
    if k == 4:
        imports.append("import Companion.Batch4A")
        i = 12
    while i < COUNTS[k]:
        choices = sorted(SOURCE.glob(f"Chunk{k}From{i}To*.lean"))
        if not choices:
            raise SystemExit(f"Missing verified interval starting at {i}")
        p = max(choices, key=lambda x: int(x.stem.split("To")[-1]))
        j = int(p.stem.split("To")[-1])
        if not i < j <= COUNTS[k] or not p.with_suffix(".olean").exists():
            raise SystemExit(f"Invalid interval {p}")
        imports.append("import ProofParts." + p.stem)
        i = j
    baseline = (ROOT / "Companion/Through5.lean").read_text(encoding="utf-8")
    header = baseline[baseline.index("noncomputable section"):baseline.index("theorem checks3")]
    # Reuse exactly the owner theorem's conclusion and change only the horizon.
    statement = baseline[baseline.index("theorem bias_layer5"):baseline.index(" := by\n  refine bias_through")]
    statement = statement.replace("bias_layer5", f"bias_layer{k+2}").replace("3 < n", f"{k} < n")
    statement = statement.replace("k \u2264 3", f"k \u2264 {k}")
    source = "\n".join(imports) + "\n" + header
    source += f"theorem checks{k} : checkCols {k} = true := by join_checked {k}\n\n"
    source += statement + f" := by\n  refine bias_through n {k} (by omega) far ?_ \u03b5 he\n"
    source += "  intro j lo hi\n  interval_cases j\n"
    source += "".join(f"  \u00b7 exact checks{j}\n" for j in range(3,k+1))
    source += f"#print axioms bias_layer{k+2}\nend Drift.Certificate.Cert\nend LeanNewton.Weak\nend\n"
    build(f"Through{k+2}", source)


def configure():
    os.chdir(ROOT)
    provider = ROOT.parent / "LeanLensingDerivation"
    import verify
    if verify.fingerprint() != ("b9a7035d08f7cd3e8919cc97728a6113cacec2cfd08801c2e5f92a09997775e0",458):
        raise SystemExit("changed lensing sources")
    deps = json.loads((provider / ".lake/package-overrides.json").read_text(encoding="utf-8"))
    paths = [OUT, LIB, provider / ".lake/build/lib/lean"]
    paths.extend(Path(d["dir"]) / ".lake/build/lib/lean" for d in deps["packages"])
    os.environ["LEAN_PATH"] = os.pathsep.join(str(p.resolve()) for p in paths)
    os.environ["LEAN_NUM_THREADS"] = "1"


def chunk_source(k, i, size):
    suffix = str(k) if k > 3 else ""
    owner = "ProofParts" if k >= 5 else "Companion"
    base = f"import Companion.BatchChunks\nimport {owner}.BatchWeights{suffix}\n"
    options = "set_option maxRecDepth 65536\nset_option maxHeartbeats 100000000\n"
    return base + options + f"bounded_slice {k} {i} {size}\n"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("radius", type=int, choices=COUNTS)
    parser.add_argument("start", type=int)
    parser.add_argument("end", type=int, help="exclusive")
    parser.add_argument("--size", type=int, default=12)
    parser.add_argument("--assemble", action="store_true")
    parser.add_argument("--through-eight", action="store_true",
                        help="check each complete horizon in sequence, starting at layer six")
    args = parser.parse_args()
    k = args.radius
    if args.through_eight:
        if (k, args.start, args.end) != (4, 12, 313):
            parser.error("--through-eight starts at 4 12 313")
        for radius in (4, 5, 6):
            command = [sys.executable, "-B", "-X", "utf8", str(Path(__file__).resolve()),
                       str(radius), str(12 if radius == 4 else 0), str(COUNTS[radius]),
                       "--size", str(min(args.size, {4: 12, 5: 6, 6: 3}[radius])), "--assemble"]
            subprocess.run(command, check=True)
        return
    if not (0 <= args.start < args.end <= COUNTS[k] and args.size > 0):
        parser.error("invalid interval")
    configure()
    options = "set_option maxRecDepth 65536\nset_option maxHeartbeats 100000000\n"
    if k >= 5:
        for j in range(5,k+1):
            prev = "ProofParts" if j > 5 else "Companion"
            build(f"BatchWeights{j}", f"import {prev}.BatchWeights{j-1}\n" + options
                  + f"extend_grid {j}\ncache_rim {j}\n")
    if k >= 5 and args.start == 0 and args.end == COUNTS[k] and args.assemble:
        import fast_batches
        fast_batches.run(k, min(args.size, 6 if k == 5 else 3))
        assemble(k)
        return

    def interval(i, size):
        name = f"Chunk{k}From{i}To{i+size}"
        # A completed split is reusable even after a restart.
        half = size // 2
        split = SOURCE / f"Chunk{k}From{i}To{i+half}.olean"
        if not (half and split.exists() and not (SOURCE / (name + ".olean")).exists()):
            try:
                build(name, chunk_source(k, i, size))
                return
            except MemoryLimit:
                if not half:
                    raise
                progress(f"splitting {name} at {i + half}")
        interval(i, half)
        interval(i + half, size - half)

    for i in range(args.start, args.end, args.size):
        interval(i, min(args.size, args.end-i))

    if args.assemble:
        assemble(k)


if __name__ == "__main__":
    sys.modules.setdefault("next_batches", sys.modules[__name__])
    main()
