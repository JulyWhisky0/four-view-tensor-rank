"""Read and replay the released proof object, without Mathlib or project .oleans.

Uses a temporary directory. The external artifact ATG.export.gz is optional
for source builds but required by this standalone check. Only Python's standard
library and the version of Lean in lean-toolchain are used.
"""
import argparse
import gzip
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
ALLOWED = {"Classical.choice","Quot.sound","propext"}


def require(value, why):
    if not value:
        raise ValueError(why)


def scan(path, audit):
    expected = [s.split()[-1] for s in audit.read_text(encoding="utf-8-sig").splitlines()
                if s.startswith("#print axioms ")]
    require(expected and len(set(expected)) == len(expected),"empty or repeated audit target")
    found, axioms = set(), set()
    names = {0:""}
    with path.open("rb") as data:
        meta = json.loads(next(data))["meta"]
        require(meta["lean"]["version"]=="4.36.0","unexpected Lean release")
        for line in data:
            item = json.loads(line)
            if "in" in item:
                part = item["str"] if "str" in item else item["num"]
                last = part["str"] if "str" in part else str(part["i"])
                prefix = names[part["pre"]]
                require(item["in"] not in names,"duplicate name index")
                names[item["in"]] = prefix + "." + last if prefix else last
            elif "axiom" in item:
                axioms.add(names[item["axiom"]["name"]])
            elif "thm" in item:
                decl = item["thm"]
                name = names[decl["name"]]
                if name.startswith("ATG."):
                    require("value" in decl and name not in found,"missing proof or duplicate "+name)
                    found.add(name)
    missing = set(expected) - found
    require(not missing,"missing theorem(s): "+str(sorted(missing)[:8]))
    require(axioms==ALLOWED,"unexpected exported axioms: "+str(axioms))
    return dict(lean=meta["lean"],format=meta["format"],named_theorems=len(expected),
                ATG_theorem_entries_including_generated=len(found),axioms=sorted(axioms))


def sdk_path(requested):
    if requested is not None:
        return requested.resolve()
    here = ROOT / ".work/lean-4.36.0-windows"
    if (here/"bin/lean.exe").is_file():
        return here
    return Path(subprocess.check_output(["lean","--print-prefix"],cwd=ROOT,text=True).strip())


def tool(sdk,name):
    path = sdk/"bin"/(name+(".exe" if os.name=="nt" else ""))
    if not path.is_file():
        raise FileNotFoundError(f"Missing compiler tool {path}. Supply --sdk <installation-directory>.")
    return str(path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--file",type=Path,default=ROOT/"ATG.export.gz")
    parser.add_argument("--sdk",type=Path)
    parser.add_argument("--inspect-only",action="store_true",
                        help="only check bytes, theorem names and axioms, without a kernel replay")
    args = parser.parse_args()
    meta = json.loads((ROOT/"proof-object.json").read_text(encoding="utf8"))
    audit = ROOT/"Audit.lean"
    require(sha256(audit.read_bytes()).hexdigest()==meta["audit_sha256"],"Audit.lean differs")
    with TemporaryDirectory(prefix="atg-check-") as tmp:
        dst = Path(tmp)/"ATG.export"
        digest = sha256()
        size = 0
        with gzip.open(args.file,"rb") as source, dst.open("wb") as out:
            while chunk := source.read(1024*1024):
                size += len(chunk)
                require(size <= meta["export_bytes"],"unexpected decompressed length")
                digest.update(chunk)
                out.write(chunk)
        require(size==meta["export_bytes"] and digest.hexdigest()==meta["export_sha256"],
                "export checksum mismatch")
        print("Uncompressed SHA256",digest.hexdigest(),flush=True)
        results = scan(dst,audit)
        require(results==meta["contents"],"unexpected export structure")
        print(json.dumps(results,indent=2),flush=True)
        if args.inspect_only:
            print("Structural checks passed. No proof terms were kernel-checked in this mode.")
            return
        sdk = sdk_path(args.sdk)
        clean = {k:v for k,v in os.environ.items()
                 if k.upper() not in {"LEAN_PATH","LEAN_SRC_PATH","LEAN_SYSROOT","LEAN_LIBDIR"}}
        clean.setdefault("LEAN_NUM_THREADS","2")
        version = subprocess.check_output([tool(sdk,"lean"),"--version"],cwd=tmp,env=clean,text=True)
        require("version 4.36.0," in version and results["lean"]["githash"] in version,
                "unexpected Lean toolchain: "+version)
        for name in ("leanchecker","leanchecker-paranoid"):
            proc = subprocess.run([tool(sdk,name),"--from-export",str(dst)],cwd=tmp,env=clean,
                                  stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            msg = proc.stdout.decode("utf8",errors="replace").strip()
            print(name,msg,flush=True)
            require(proc.returncode==0 and "accepts the solution" in msg,"failed: "+name)
    print("PASS: both Lean default-kernel replays, without project or Mathlib imports")


if __name__=="__main__":
    main()
