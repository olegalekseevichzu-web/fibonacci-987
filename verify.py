"""Run with Python 3.9+ from an unpacked copy of this project."""
from pathlib import Path
import argparse
import os
import re
import subprocess

ROOT = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description="Build A273003 and verify the axiom lists.")
parser.add_argument("--packages", type=Path, help="Local Lake package overrides for pinned source trees")
parser.add_argument("--skip-cache", action="store_true", help="Use an already populated mathlib build")
args = parser.parse_args()
lake = ["lake"]
if args.packages:
    lake.append("--packages=" + str(args.packages.resolve()))
os.environ.setdefault("LEAN_NUM_THREADS", "4")

def run(*cmd, capture=False):
    print("+", " ".join(cmd), flush=True)
    return subprocess.run(cmd, check=True, cwd=ROOT, text=True,
                          stdout=subprocess.PIPE if capture else None).stdout

version = run("lean", "--version", capture=True)
print(version.strip())
if not re.search(r"version 4\.36\.0\b", version):
    raise SystemExit("Expected Lean 4.36.0")
if not args.skip_cache:
    run(*lake, "exe", "cache", "get")
run(*lake, "build")
out = run(*lake, "env", "lean", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
          "Fibonacci987.lean", capture=True)
print(out, end="")
expected = {"propext", "Classical.choice", "Quot.sound"}
for name in ("Matveev.matveev_real", "Fib987.blockGrowth", "OMA.prefixVerified",
             "OMA.suffixVerified", "OMA.S_oeis_a273003.main"):
    match = re.search(re.escape("'" + name + "' depends on axioms: ") + r"\[([^\]]*)\]", out)
    if not match:
        raise SystemExit("Missing axiom report for " + name)
    used = {a.strip() for a in match.group(1).split(",") if a.strip()}
    if not used.issubset(expected):
        raise SystemExit("Unexpected axioms for " + name + ": " + str(used - expected))
print("Verified A273003: OMA.S_oeis_a273003.main")
