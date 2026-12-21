"""Build all local proof modules and run the compiled declaration audit."""
import pathlib
import subprocess
import sys

root = pathlib.Path(__file__).resolve().parent
name = 'LeanNewtonDerivation'
modules = [name] + sorted(".".join(f.relative_to(root).with_suffix("").parts)
                         for f in (root / name).rglob("*.lean"))
lake = ["lake", *sys.argv[1:]]
# Avoid simultaneous large mathlib imports on memory-limited machines.
for target in [name + ".Adjacent", name + ".Release", name]:
    subprocess.run(lake + ["build", target], check=True, cwd=root)
out = subprocess.run(lake + ["env", "lean", "-DwarningAsError=true", "Audit.lean"], cwd=root,
                     stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
sys.stdout.buffer.write(out.stdout)
out.check_returncode()
lines = out.stdout.decode("utf8").splitlines()
seen = {line.split()[-1] for line in lines if name + "_AUDITED_MODULE " in line}
if seen != set(modules) or not any(name + "_ENVIRONMENT_AUDIT_PASS" in s for s in lines):
    raise SystemExit("Incomplete audit: " + repr(seen ^ set(modules)))
