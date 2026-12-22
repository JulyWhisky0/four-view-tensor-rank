"""Compile the Lean project in import order. Run python check.py --audit.
Specific module names can be passed for development after a full run.
"""
from pathlib import Path
import json
import os
import re
import subprocess
import sys
import time

root = Path(__file__).resolve().parent
os.chdir(root)
work = root / ".work"
sdk = work / "lean-4.36.0-windows"
lib = work / "mathlib"
out = root / ".lake/build/lib/lean"
logdir = root / "logs"
(out / "ATG").mkdir(exist_ok=True, parents=True)
logdir.mkdir(exist_ok=True)
env = os.environ.copy()
env.setdefault("LEAN_NUM_THREADS", "2")

def source(name):
    return Path(name+".lean") if name in ("ATG", "Audit") else Path("ATG", name+".lean")

def imports(name):
    return re.findall(r"^import ATG\.(\w+)\s*$", source(name).read_text(encoding="utf-8-sig"), re.M)

def order():
    result, seen = [], set()
    def visit(name):
        if name in result:
            return
        if name in seen:
            raise ValueError(f"cyclic dependency: {name}")
        seen.add(name)
        for dep in imports(name):
            visit(dep)
        result.append(name)
    visit("ATG")
    missing = {s.stem for s in Path("ATG").glob("*.lean")} - seen
    if missing:
        raise ValueError(f"Not imported by ATG.lean: {sorted(missing)}")
    return result

mods = order()

def theorem_names():
    by_file = {}
    for name in mods[:-1]:
        s = source(name).read_text(encoding="utf-8-sig")
        namespaces = re.findall(r"^namespace (\S+)", s, re.M)
        if len(namespaces) != 1:
            raise ValueError(f"Check namespaces manually in {name}")
        ts = re.findall(r"^(?:@\[[^\]]+\]\s+)?(?:theorem|lemma)\s+([^\s(:]+)",s,re.M)
        by_file[name] = [namespaces[0]+"."+t for t in ts]
    return by_file

def audit_text():
    lines = ["import ATG", "", "/-! Axiom audit for every named theorem in the project. -/"]
    for mod, names in theorem_names().items():
        lines.extend(["", "-- ATG."+mod])
        lines.extend("#print axioms "+name for name in names)
    lines += ["", "-- The full statements of the main conclusions."]
    lines += ["#check ATG."+n for n in [
        "strict_ring", "border_ring", "border_hamming", "border_frobenius", "nonnegative_iff",
        "optimal_nonnegative", "Mask.lower", "Mask.attain", "Survey.count",
        "Survey.two_errors", "Survey.two_energy", "Survey.nonneg_lower", "Survey.nonneg_attain",
        "Survey.nonneg_exact", "Cutoff.constant_iff", "Cutoff.unique_iff", "collision_bound",
        "hamming_optimal_iff", "Mask.winner_count", "Survey.two_winner_count", "Survey.two_curve",
        "Survey.standard_curve", "split_gap", "score_eq_iff_grid", "Top.equality_iff",
        "Tight.single", "Tight.split", "Tight.patch", "Tight.error_count", "Tight.hit_bounds",
        "Tight.address_bound", "Mask.capacity", "Survey.joint_minimum_iff",
        "Survey.separation_iff", "Survey.first_two_levels", "Mask.realize_levels",
        "Mask.level_iff", "Mask.level_extremes", "Mask.worst", "Survey.levels",
        "Survey.all_hits", "Survey.worst", "prescribed_iff", "Mask.fixedWinners_eq", "Mask.directedAt_eq",
        "Survey.hv_order", "Survey.package_winners", "Survey.package_joint", "Survey.package_curve",
        "Survey.package_first_two", "Survey.standard_package", "Survey.large_package_all_hits"]]
    return "\n".join(lines)+"\n"

local = (sdk/"bin/lean.exe").is_file() and (lib/".lake/build/lib/lean").is_dir()
if local:
    paths = [out,lib/".lake/build/lib/lean"]+sorted((lib/".lake/packages").glob("*/.lake/build/lib/lean"))
    env["LEAN_PATH"] = os.pathsep.join(map(str,paths))
else:
    # After lake update and lake exe cache get, ask Lake for its full, pinned environment.
    result = subprocess.check_output(["lake","env",sys.executable,"-c",
        "import json,os; print(json.dumps(os.environ['LEAN_PATH']))"],
        text=True)
    search = json.loads(result.strip().splitlines()[-1])
    env["LEAN_PATH"] = os.pathsep.join([str(out)]+[str(Path(p).resolve()) for p in search.split(os.pathsep) if p])
    # An elan proxy may be on PATH. Resolve the actual toolchain directory.
    sdk = Path(subprocess.check_output(["lake","env","lean","--print-prefix"],text=True).strip())

def tool(name):
    p = sdk/"bin"/(name+(".exe" if os.name=="nt" else ""))
    if not p.is_file():
        raise FileNotFoundError(f"{name} unavailable in {sdk}/bin")
    return [str(p)]

lean = tool("lean")

def compile_one(name):
    if name not in mods + ["Audit"]:
        raise ValueError(f"No such module: {name}")
    src = source(name)
    args = lean + ["-DwarningAsError=true",str(src)]
    if name != "Audit":
        args += ["-o",str(out/src.with_suffix(".olean"))]
    print(f"Checking {src}",flush=True)
    t = time.monotonic()
    p = subprocess.run(args, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    msg = p.stdout.decode("utf-8",errors="replace").replace("\r\n","\n")
    (logdir/(name+".txt")).write_text(msg,encoding="utf-8",newline="\n")
    if msg and (name!="Audit" or p.returncode):
        print(msg,end="",flush=True)
    if p.returncode or "warning:" in msg:
        raise SystemExit(f"FAILED {name}, exit code {p.returncode}. See logs/{name}.txt")
    print(f"OK {name} {time.monotonic()-t:.2f} s",flush=True)

if __name__ == "__main__":
    if "--write-audit" in sys.argv:
        source("Audit").write_text(audit_text(),encoding="utf-8",newline="\n")
        print("Generated Audit.lean for",sum(map(len,theorem_names().values())),"theorems")
        sys.exit(0)
    todo = [x for x in sys.argv[1:] if x != "--audit"] or mods[:]
    if "--audit" in sys.argv:
        todo.append("Audit")
    for name in todo:
        compile_one(name)
