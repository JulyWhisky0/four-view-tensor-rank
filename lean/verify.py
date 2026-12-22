"""Full source rebuild, data check, axiom audit and fresh replay.
Use --independent as well for the pinned Lean4Lean source pass.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from graphlib import TopologicalSorter
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import check
from replay import replay, check_axioms
from extra_replay import independent, REV, source_hash

def inputs():
    files = [check.source(n) for n in check.mods + ["Audit"]]
    files += [Path(p) for p in ["lean-toolchain","lakefile.toml","data/tracks.csv",
             "make_survey.py","audit_bal.py","verify.py","check.py","replay.py","extra_replay.py"]]
    return {p.as_posix():sha256(p.read_bytes()).hexdigest() for p in files}

def rebuild(jobs):
    graph = TopologicalSorter({name: check.imports(name) for name in check.mods})
    graph.prepare()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        pending = {}
        while graph.is_active():
            for name in graph.get_ready():
                pending[pool.submit(check.compile_one,name)] = name
            completed, _ = wait(pending,return_when=FIRST_COMPLETED)
            for task in completed:
                task.result()
                graph.done(pending.pop(task))
    check.compile_one("Audit")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--independent",action="store_true",help="also run Lean4Lean per project module")
    parser.add_argument("--jobs",type=int,default=1,help="maximum concurrent Lean processes")
    parser.add_argument("--bal",action="store_true",help="also compare against a local BAL archive")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    record = check.logdir/"verification.json"
    before = inputs()
    def save():
        record.write_text(json.dumps(report,indent=2,ensure_ascii=False)+"\n",encoding="utf-8",newline="\n")
    report = dict(started=datetime.now(timezone.utc).isoformat(),status="running",sha256=before)
    save()
    try:
        run(args,record,before,report,save)
    except BaseException as exc:
        report.update(status="failed",error=str(exc),finished=datetime.now(timezone.utc).isoformat())
        save()
        raise

def run(args,record,before,report,save):
    version = subprocess.check_output(check.lean+["--version"],text=True).strip()
    if "version 4.36.0," not in version:
        raise RuntimeError("Unexpected version: "+version)
    print(version,flush=True)
    if args.bal:
        subprocess.run([sys.executable,"audit_bal.py"],check=True)
    report["raw_BAL_checked"] = args.bal
    subprocess.run([sys.executable,"make_survey.py"],check=True)
    for name in check.mods+["Audit"]:
        text = check.source(name).read_text(encoding="utf-8-sig")
        if re.search(r"\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern|sorryAx)\b",text):
            raise ValueError("Forbidden proof shortcut or declaration in "+name)
    if check.source("Audit").read_text(encoding="utf-8-sig") != check.audit_text():
        raise RuntimeError("Audit.lean is stale. Run python check.py --write-audit")
    # Remove only the listed project object files. No imports are downloaded or deleted.
    for name in check.mods:
        obj = check.out/check.source(name).with_suffix(".olean")
        if not obj.resolve().is_relative_to(check.out.resolve()) or obj.is_symlink():
            raise RuntimeError(f"Unsafe output file {obj}")
        obj.unlink(missing_ok=True)
    rebuild(args.jobs)
    replay()
    report.update(lean=version, modules=check.mods[:-1],theorems=len(check_axioms()),
                  axioms_log_sha256=sha256((check.logdir/"Audit.txt").read_bytes()).hexdigest(),
                  export_bytes=(check.work/"ATG.export").stat().st_size,
                  export_sha256=sha256((check.work/"ATG.export").read_bytes()).hexdigest(),
                  fresh=["leanchecker","leanchecker-paranoid"])
    save()
    if args.independent:
        report.update(lean4lean_revision=REV,lean4lean_checked=independent(jobs=args.jobs),
                      lean4lean_sources_sha256=source_hash())
    if before != inputs():
        raise RuntimeError("One or more checked inputs changed during verification")
    report.update(status="passed",finished=datetime.now(timezone.utc).isoformat())
    save()
    print("PASS:",len(report["modules"]),"modules,",report["theorems"],"theorems. See",record,flush=True)

if __name__=="__main__":
    main()
