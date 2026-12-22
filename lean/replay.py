"""Export all audited theorems with their transitive dependencies.
Run two Lean tools on the same export. These are not two independent kernels.
"""
from check import work, logdir, env, tool, source, audit_text, theorem_names
from pathlib import Path
import hashlib
import re
import subprocess
import sys
import time

def check_axioms():
    if source("Audit").read_text(encoding="utf-8-sig") != audit_text():
        raise ValueError("Stale audit list, run python check.py --write-audit")
    names = [n for ns in theorem_names().values() for n in ns]
    if not names or len(names) != len(set(names)):
        raise ValueError("Empty or duplicated theorem list")
    allowed = {"propext","Classical.choice","Quot.sound"}
    axiom_report = (logdir/"Audit.txt").read_text(encoding="utf-8")
    lines = [line for line in axiom_report.splitlines() if line.startswith("'ATG.")]
    if len(lines)!=len(names):
        raise ValueError("Incomplete axiom report")
    for name, line in zip(names,lines):
        if line == f"'{name}' does not depend on any axioms":
            continue
        match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]",line)
        if not match or match[1]!=name or set(match[2].split(", ")) - allowed:
            raise ValueError("Unrecognized theorem or axiom: "+line)
    print(f"Axioms OK for all {len(names)} named theorems",flush=True)
    return names

def replay():
    work.mkdir(exist_ok=True)
    dst = work/"ATG.export"
    names = check_axioms()
    print(f"Exporting all {len(names)} named theorems with dependencies",flush=True)
    with dst.open("wb") as f:
        subprocess.run(tool("leanexport")+["ATG","--"]+names,env=env,stdout=f,check=True)
    size = dst.stat().st_size
    if not size:
        raise ValueError("Empty export")
    print("Export bytes",size,"SHA256",hashlib.sha256(dst.read_bytes()).hexdigest(),flush=True)
    for name in ["leanchecker","leanchecker-paranoid"]:
        print("Checking with",name,flush=True)
        t = time.monotonic()
        p = subprocess.run(tool(name)+["--from-export",str(dst)],env=env,
                           stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        msg = p.stdout.decode("utf-8",errors="replace").replace("\r\n","\n")
        (logdir/(name+".txt")).write_text(msg+"\nExit code: "+str(p.returncode)+"\n",encoding="utf-8",newline="\n")
        print(msg[:1300],flush=True)
        if p.returncode or "accepts the solution" not in msg:
            raise RuntimeError(f"Replay failed: {name}, exit code {p.returncode}")
        print("OK",name,round(time.monotonic()-t,2),"s",flush=True)

if __name__=="__main__":
    replay()
