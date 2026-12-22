"""Check the local release byte manifest and cross-check the audit receipts.

This check needs only Python. To check proof terms, run replay_export.py or
rebuild from scratch using verify.py. A manifest detects accidental changes
but is not an external signature.
"""
from pathlib import Path
import hashlib
import json
import re

ROOT=Path(__file__).resolve().parent


def require(value,reason):
    if not value:
        raise ValueError(reason)


def item(name):
    p=ROOT/name
    require(not p.is_symlink() and p.resolve().is_relative_to(ROOT) and p.is_file(),
            "missing or invalid file "+name)
    return p


def digest(name):
    d=hashlib.sha256()
    with item(name).open("rb") as src:
        while block:=src.read(1024*1024):
            d.update(block)
    return d.hexdigest()


def read(name):
    return item(name).read_text(encoding="utf-8-sig")


def receipts():
    report=json.loads(read("logs/verification.json"))
    require(report["status"]=="passed" and report["raw_BAL_checked"],"unfinished or partial run")
    require(set(report["fresh"])=={"leanchecker","leanchecker-paranoid"},"missing export check")
    for name,value in report["sha256"].items():
        require(digest(name)==value,"run input changed: "+name)
    require(digest("logs/Audit.txt")==report["axioms_log_sha256"],"audit log changed")
    require(set(report["modules"])==set(report["lean4lean_checked"]),"Lean4Lean list mismatch")
    require({p.stem for p in (ROOT/"ATG").glob("*.lean")}==set(report["modules"]),"module mismatch")
    for name,n in report["lean4lean_checked"].items():
        log=read("logs/l4l-"+name+".txt")
        require(n>0 and re.search(rf"^checked {n} declarations$",log,re.M) and
                log.rstrip().endswith("Exit code: 0"),"Lean4Lean did not check "+name)
    for checker in report["fresh"]:
        log=read(f"logs/{checker}.txt")
        require("accepts the solution" in log and log.rstrip().endswith("Exit code: 0"),checker)
    names=re.findall(r"^#print axioms (\S+)$",read("Audit.lean"),re.M)
    audit=read("logs/Audit.txt")
    lines=[s for s in audit.splitlines() if s.startswith("'ATG.")]
    require(len(names)==len(set(names))==report["theorems"]==len(lines),"theorem list mismatch")
    for n,line in zip(names,lines,strict=True):
        if line==f"'{n}' does not depend on any axioms":
            continue
        head=f"'{n}' depends on axioms: ["
        require(line.startswith(head) and line.endswith("]") and
                set(line[len(head):-1].split(", "))<={"propext","Quot.sound","Classical.choice"},
                "unexpected axiom: "+line)
    require(set(re.findall(r"^### (ATG\.\S+)$",read("THEOREMS.md"),re.M))==set(names),
            "index coverage mismatch")
    refs=set(re.findall(r"ATG[.][a-zA-Z0-9_.]+",read("proof.typ")))
    require(refs<=set(names),"unknown theorem in typeset proof")
    obj=json.loads(read("proof-object.json"))
    require(obj["audit_sha256"]==digest("Audit.lean") and
            obj["export_sha256"]==report["export_sha256"] and
            obj["export_bytes"]==report["export_bytes"] and
            obj["contents"]["named_theorems"]==len(names),"export receipt mismatch")
    require(obj["export_sha256"] in read("logs/offline.txt") and
            "PASS: both Lean default-kernel replays" in read("logs/offline.txt"),"offline replay log")
    require("PASS: rational examples" in read("logs/examples.txt"),"non-Lean example log")
    if (ROOT/"ATG.export.gz").exists():
        require(digest("ATG.export.gz")==obj["gzip_sha256"],"compressed object mismatch")
        print("Compressed object matches proof-object.json")
    else:
        print("Source-only folder. No external ATG.export.gz supplied.")
    print(len(report["modules"]),"modules,",len(names),"named theorems,",
          sum(report["lean4lean_checked"].values()),"Lean4Lean declarations,",len(refs),"paper references")
    return report


def main():
    manifest={}
    for entry in read("SHA256SUMS").splitlines():
        value,name=entry.split("  ",1)
        require(name not in manifest,"repeated path")
        require(digest(name)==value,"changed release file: "+name)
        manifest[name]=value
    report=receipts()
    require(set(report["sha256"])<=set(manifest),"incomplete byte manifest")
    print("PASS:",len(manifest),"release files checked. No new kernel run requested.")


if __name__=="__main__":
    main()
