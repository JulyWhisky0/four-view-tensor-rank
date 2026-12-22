"""Optional Lean4Lean pass. Recompile the checker and run one process per module.
Only the declarations introduced in each module are rechecked, relative to its imports.
The dependency-complete replay of exported theorems is handled by replay.py.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from hashlib import sha256
import re
import subprocess
import sys
from check import env, lean, logdir, mods, os, work

REV = "d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436"
SRC = work/"l4l"
SOURCE_HASH = "a0a2e1379405bc6ea12e844b3db0d035cd2957f574e02e9defc7e03d26bff817"

def source_hash():
    files = ["Main.lean"] + sorted(p.relative_to(SRC).as_posix() for p in (SRC/"Lean4Lean").rglob("*.lean"))
    return sha256(b"".join(p.encode() + b"\x00" + sha256((SRC/p).read_bytes().replace(
        b"\r\n", b"\n")).digest() for p in files)).hexdigest()

def prepare():
    if not (SRC/"Main.lean").is_file():
        raise RuntimeError(f"Place lean4lean revision {REV} at .work/l4l as described in README.md")
    if (SRC/".git").exists():
        actual = subprocess.check_output(["git","rev-parse","HEAD"],cwd=SRC,text=True).strip()
        if actual != REV:
            raise RuntimeError(f"lean4lean {actual} differs from pinned {REV}")
    if source_hash() != SOURCE_HASH:
        raise RuntimeError('Lean4Lean sources differ from the pinned source tree')
    local_env = dict(env, LEAN_PATH=os.pathsep.join([str(SRC),env["LEAN_PATH"]]))
    done = set()
    def compile_deps(file):
        for mod in re.findall(r"^(?:public )?import (Lean4Lean[.a-zA-Z_0-9]+)",file.read_text(encoding="utf-8"),re.M):
            if mod in done:
                continue
            m = Path(*mod.split("."))
            compile_deps(SRC/m.with_suffix(".lean"))
            subprocess.run(lean+[str(m.with_suffix(".lean")),"-o",str(m.with_suffix(".olean"))],
                           env=local_env,cwd=SRC,check=True)
            done.add(mod)
    compile_deps(SRC/"Main.lean")
    print(f"Built lean4lean from {len(done)} source modules",flush=True)
    return local_env

def independent(targets=None, jobs=1):
    local_env = prepare()
    targets = targets or mods[:-1]
    def run_one(mod):
        name = mod.removeprefix("ATG.")
        if name not in mods[:-1]:
            raise ValueError(f"Expected one ATG submodule: {mod}")
        print(f"Lean4Lean {name}",flush=True)
        p = subprocess.run(lean+["--run","Main.lean","ATG."+name],cwd=SRC,env=local_env,
                           stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        msg = p.stdout.decode("utf-8",errors="replace").replace("\r\n","\n")
        (logdir/f"l4l-{name}.txt").write_text(msg+"\nExit code: "+str(p.returncode)+"\n",encoding="utf-8",newline="\n")
        print(f"{name} {msg.rstrip()[-950:]}",flush=True)
        match = re.search(r"^checked (\d+) declarations$",msg,re.M)
        if p.returncode or not match or int(match[1]) == 0:
            raise RuntimeError(f"lean4lean failed for {name}. Exit code {p.returncode}")
        return name, int(match[1])
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        checked = dict(pool.map(run_one, targets))
    print("Lean4Lean OK",len(checked),"modules,",sum(checked.values()),"declarations",flush=True)
    return checked

if __name__ == "__main__":
    independent(sys.argv[1:])
