"""Verify the local Newton/Lensing bridge after both providers have been built."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

here = Path(__file__).resolve().parent
root = here.parent
provider = root.parent / "LeanLensingDerivation"
out = root / ".lake/build/lib/lean"


def fingerprint():
    # Record the source closure, including the local unpublished proof files.
    pending = list(here.glob("*.lean"))
    files = {}
    while pending:
        src = pending.pop()
        text = src.read_text(encoding="utf-8")
        for mod in re.findall(r"^import (LightDeflection[.\w]+)", text, re.M):
            if mod in files:
                continue
            path = Path(*mod.split("."))
            dep = provider / path.with_suffix(".lean")
            obj = provider / ".lake/build/lib/lean" / path.with_suffix(".olean")
            if not obj.is_file() or obj.stat().st_mtime_ns < dep.stat().st_mtime_ns:
                raise SystemExit("Build the current Lensing provider first: " + mod)
            files[mod] = hashlib.sha256(dep.read_text(encoding="utf-8").encode()).hexdigest()
            pending.append(dep)
    for name in ("lake-manifest.json", "lean-toolchain", "lakefile.toml"):
        files[name] = hashlib.sha256((provider / name).read_text(encoding="utf-8").encode()).hexdigest()
    return hashlib.sha256(json.dumps(files, sort_keys=True).encode()).hexdigest(), len(files) - 3


def sixth_modules():
    """The owner retains the verified source, independently of the staging cache."""
    chunks = [f"Chunk4From{i}To{min(i + 12, 313)}" for i in range(12, 313, 12)]
    expected = chunks + ["Through6"]
    actual = {p.stem for p in (root / "ProofParts").glob("*.lean")}
    if actual != set(expected):
        raise SystemExit("Unexpected proof parts: " + repr(actual ^ set(expected)))
    return ["ProofParts." + name for name in expected]


def main():
    subprocess.run([sys.executable, "-B", str(here / "fourth_coefficients.py")],
                   cwd=root, check=True)
    digest, count = fingerprint()
    print("Lensing dependency closure:", count, digest, flush=True)
    if digest != "b9a7035d08f7cd3e8919cc97728a6113cacec2cfd08801c2e5f92a09997775e0":
        raise SystemExit("Lensing provider changed. Review the new proof inputs before use.")
    cfg = provider / ".lake/package-overrides.json"
    deps = json.loads(cfg.read_text(encoding="utf-8"))["packages"]
    checked = root / ".lake/next-kernel/checked"
    paths = [checked, provider / ".lake/build/lib/lean"] + [
        Path(p["dir"]) / ".lake/build/lib/lean" for p in deps]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
    cmd = ["lake", *sys.argv[1:], "env", "lean", "-s262144", "-DwarningAsError=true"]
    modules = ["Motion", "Scale", "Current", "Watch", "Persistence", "Sign",
               "WeakScale", "WeakFlow", "WeakCharge", "WeakWindow", "WeakTest",
               "WeakLimit", "Envelope", "Calibration", "Shell", "Image", "Source", "Positive",
               "Symmetry",
               "GreenBudget", "Total", "Differential",
               "SplitRate", "Wing", "Rates",
               "Constants", "RotorRate", "Witness",
               "AreaRate", "Price", "Even", "Weights",
               "Direction", "Reversal",
               "NetLinks", "NetShell", "NetBound",
               "FirstRate", "Cumulative", "Overshoot", "LinkTurn",
               "Highest", "TopField", "HighStep", "TopLink", "NoReturn",
               "MirrorWindow", "WeakHistory", "Fourth", "FourthTable",
               "FoldSupport", "FoldGeometry", "FoldInputs", "FoldBoxes",
               "FoldTotals", "FoldRoles", "FoldSecond",
               "BiasFloor", "FirstMean", "RateSupport",
               "NativeSum", "RadiusTwo",
               "SourceJet", "AdvanceJet", "ThirdFormula", "JetSeeds",
               "RemoveBath", "JetShells",
               "SignedIntervals", "OddLinear", "SignedInputs",
               "SignedBasis", "SignedLap", "SignedWell",
               "SignedAdvance", "SignedSeeds", "SignedClock",
               "SignedDomain", "SignedStencil", "SignedCoefficient",
               "SignedSum", "SignedTransfer", "SignedCache",
               "SignedWindow", "ClockBias",
               "FiniteJet", "KernelReplay", "KernelPush",
               "KernelColumns", "KernelCentral", "KernelOuter",
               "KernelBatch0", "KernelBatch1", "KernelBatch2",
               "KernelBatch3", "KernelClosure", "Balance",
               "LaterBias", "Persistent", "LongWindow", "UniformWindow",
               "PrefixRate", "ClockStencil", "ClockLoss",
               "RadiusAlgebra", "RadiusExterior", "RadiusSeeds",
               "RadiusLayers", "RadiusFlux", "RadiusSum",
               "RadiusCache", "RadiusMargin", "RadiusMotion",
               "FifthReplay", "FifthHome", "FifthField",
               "BatchGeometry", "BatchSites", "BatchSitesNext", "BatchRules",
               "BatchDriver", "BatchCommon", "BatchDot", "BatchRows",
               "BatchWeights", "BatchSpeed", "BatchExtend", "BatchSlices",
               "BatchJoin", "BatchChunks", "BatchMirror", "BatchTrace", "Batch3A", "Batch3B",
               "Batch3C", "Batch3D", "Batch3E", "Batch3F",
               "Batch3G", "Through5", "BatchWeights4", "Batch4A"]
    post = ["BandBias", "Concentration", "FiniteFall", "PairBudget", "JointRelease",
            "CycleLaw", "FirstCycle", "CycleRelease", "CycleCapacity", "CycleField", "CycleControl",
            "PeakOrder", "PeakBudget", "ClimbCheck",
            "ClimbA", "ClimbB", "ClimbC", "ClimbD", "ClimbE",
            "ClimbRows", "PeakRelease", "SevenBound", "SevenReplay", "SevenJoint",
            "DriftLaw", "DriftCone", "DriftRelease", "DriftInvariant",
            "PacketKinetic", "PacketEnvelope", "PacketForce", "PacketMotion",
            "PacketGradient", "PacketRelease", "PacketLeading", "PacketClock",
            "CoupledTangent", "MaterialCurrent", "FarKernel", "FarJets", "FarRate", "FarMotion",
            "CollectiveLink", "CollectiveNative", "CollectiveMatch",
            "CollectiveLimit", "CollectiveSky", "CollectiveReading",
            "CollectiveRecovery", "CollectiveJoint", "CollectiveResponse",
            "CollectiveDirect", "CollectiveGrowth", "CollectiveWitness",
            "CollectiveShell"]
    actual = {f.stem for f in here.glob("*.lean")} - {"Audit"}
    if set(modules + post) != actual:
        raise SystemExit("Unexpected module set: " + repr(actual ^ set(modules + post)))
    (out / "Companion").mkdir(exist_ok=True, parents=True)
    names = ["Companion." + name for name in modules] + sixth_modules() + [
        "Companion." + name for name in post]
    for name in names:
        path = Path(*name.split("."))
        dest = checked if name.startswith("ProofParts.") else out
        target = dest / path.with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(cmd + ["-j1", "-o", str(target), str(path.with_suffix(".lean"))],
                       cwd=root, check=True, env=env)
    audit = subprocess.run(cmd + ["Companion/Audit.lean"], cwd=root, check=True, env=env,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    sys.stdout.buffer.write(audit.stdout)
    lines = audit.stdout.decode("utf8").splitlines()
    seen = {line.split()[-1] for line in lines if "NewtonCompanion_AUDITED_MODULE " in line}
    if seen != set(names) or not any(
            "NewtonCompanion_ENVIRONMENT_AUDIT_PASS" in line for line in lines):
        raise SystemExit("Incomplete audit: " + repr(seen))
    # This executable check is independent of the kernel declaration audit.
    subprocess.run(cmd + ["CheckFourth.lean"], cwd=root, check=True, env=env)
    if fingerprint()[0] != digest:
        raise SystemExit("The provider changed during the check.")


if __name__ == "__main__":
    main()
