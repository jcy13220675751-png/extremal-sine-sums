"""Replay the project with one local module at a time, then audit its main theorems."""
from pathlib import Path
from ast import literal_eval
from itertools import permutations
import os
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent

def lean_path(module):
    return ROOT.joinpath(*module.split(".")).with_suffix(".lean")

def dependency_order(root):
    seen = set()
    order = []

    def visit(module):
        if module in seen:
            return
        seen.add(module)
        source = lean_path(module).read_text(encoding="utf-8-sig")
        for dependency in re.findall(r"^import\s+(SinSum(?:\.\w+)+)\s*$", source, re.M):
            visit(dependency)
        order.append(module)

    visit(root)
    return order

def main():
    mode = sys.argv[1] if len(sys.argv) == 2 else ""
    if len(sys.argv) > 2 or mode not in ("", "--general", "--checks"):
        sys.exit("Usage: python verify.py [--general | --checks]")
    general = mode == "--general"
    lake = shutil.which("lake") or str(Path.home()/".elan"/"bin"/
                                       ("lake.exe" if os.name == "nt" else "lake"))
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "1"
    module = "SinSum.General" if general else "SinSum"
    order = [module] if mode == "--checks" else dependency_order(module)
    for index, name in enumerate(order, 1):
        print(f"Checking {index}/{len(order)}  {name}", flush=True)
        subprocess.run([lake, "--log-level=error", "build", name], cwd=ROOT, env=env, check=True)
    if general:
        return

    output = subprocess.check_output([lake, "env", "lean", "Audit.lean"],
                                     cwd=ROOT, env=env, encoding="utf-8")
    print(output)
    audited = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    required = set(re.findall(r"^#print axioms (\S+)",
                              (ROOT/"Audit.lean").read_text(encoding="utf-8"), re.M))
    if set(name for name, _ in audited) != required:
        sys.exit("Incomplete axiom audit")
    for name, values in audited:
        extra = {x.strip() for x in values.split(",")} - allowed
        if extra:
            sys.exit(f"Unexpected axioms in {name}: {extra}")
    print(f"Verified {len(audited)} public theorem dependency lists.")
    examples = subprocess.check_output([lake, "env", "lean", "Examples.lean"],
                                       cwd=ROOT, env=env, encoding="utf-8").splitlines()
    if examples != ["true", "(true, true)", "true", "false"]:
        sys.exit(f"Unexpected executable example output: {examples}")
    print("Verified four executable examples.")
    for n, freq in enumerate(([1], [1, 3], [1, 3, 7], [1, 3, 7, 17]), 1):
        run = subprocess.check_output([lake, "env", "lean", "--run", "Run.lean", str(n)],
                                      cwd=ROOT, env=env, encoding="utf-8").splitlines()
        if not run[0].endswith(str(freq)):
            sys.exit(f"Unexpected optimal frequencies for n={n}")
        systems = [literal_eval(s) for s in run[4:]]
        rays = list(permutations(freq))
        if len(systems) != len(rays):
            sys.exit(f"Unexpected number of equation systems for n={n}")
        for a in rays:
            hits = sum(all(len(row) == n and sum(x*y for x, y in zip(row, a)) == 0
                           for row in system) for system in systems)
            if hits != 1:
                sys.exit(f"Expected exactly one accepting system for the permutation {a}")
        print(f"Ran exact solver for n={n}, obtained {freq} and {len(systems)} systems.")

if __name__ == "__main__":
    main()
