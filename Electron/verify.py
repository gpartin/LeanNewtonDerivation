"""Check the electron probe against the pinned collective and Dirac builds."""
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
DIRAC = ROOT.parent / "LeanDiracDerivation"
PIN = "0885f746890bd0c57875f0812130f3cba810ba01"
MODULES = ("Rest", "Response", "Far", "Boundary", "Spectrum",
           "Fourier", "Modes", "Evolution", "Launch", "Tail", "Control", "Balance", "Impulse", "Recoil", "Skew", "Center",
           "Interference", "Radial", "HalfTurn", "Fold", "Seven", "Epoch", "PhasePair", "Extract", "Comparison",
           "Budget", "Parts", "LimitBound", "Duration", "FocusRows", "PhaseCost", "PairDirection")


def check():
    sys.path.insert(0, str(ROOT / "Companion"))
    import next_batches as cached

    cached.configure()  # checks the existing 458-file provider fingerprint
    git = ["git", "-C", str(DIRAC)]
    head = subprocess.check_output(git + ["rev-parse", "HEAD"], text=True).strip()
    if head != PIN:
        raise SystemExit(f"Expected Dirac {PIN}, found {head}")
    subprocess.run(git + ["diff", "--exit-code", "HEAD", "--", "FieldBridge.lean",
                          "LeanDirac", "lakefile.lean", "lean-toolchain"], check=True)
    out = cached.OUT / "Electron"
    out.mkdir(parents=True, exist_ok=True)
    names = {p.stem for p in (ROOT / "Electron").glob("*.lean")}
    if names != set(MODULES) | {"Audit"}:
        raise SystemExit("Check electron audit coverage")
    cmd = ["lean", "-j1", "-M2800", "-s65536", "-DwarningAsError=true"]
    for audit in ["Audit.lean", "Companion/Audit.lean"]:
        subprocess.run(cmd + [audit], check=True)
    # The Lensing dependency cache omits FieldBridge and SpectralTails.
    os.environ["LEAN_PATH"] = str(DIRAC / ".lake/build/lib/lean") + os.pathsep + os.environ["LEAN_PATH"]
    for name in MODULES:
        subprocess.run(cmd + ["-o", str(out / (name + ".olean")),
                              "Electron/" + name + ".lean"], check=True)
    subprocess.run(cmd + ["Electron/Audit.lean"], check=True)


if __name__ == "__main__":
    check()
