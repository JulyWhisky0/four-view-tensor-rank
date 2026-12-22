"""Get all theorem signatures from Lean and pair them with audited source locations."""
from collections import Counter
from pathlib import Path
import re
import subprocess
import check
from replay import check_axioms


def main():
    names = check_axioms()
    by_file = check.theorem_names()
    audit = (check.logdir/"Audit.txt").read_text(encoding="utf8")
    deps = {}
    for line in audit.splitlines():
        if line.startswith("'ATG."):
            name = line.split("'")[1]
            deps[name] = line.split("[",1)[1][:-1] if "[" in line else "无"
    assert list(deps)==names
    check.work.mkdir(exist_ok=True)
    listing = check.work/"Statements.lean"
    listing.write_text("import ATG\n\n"+"\n".join("#check "+n for n in names)+"\n",
                       encoding="utf8",newline="\n")
    proc = subprocess.run(check.lean+["-DwarningAsError=true",str(listing)],env=check.env,
                          stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    result = proc.stdout.decode("utf8").replace("\r\n","\n")
    if proc.returncode:
        raise RuntimeError(result[-2300:])
    (check.logdir/"statements.txt").write_text(result,encoding="utf8",newline="\n")
    lines = result.splitlines()
    starts = []
    for n in names:
        pos = starts[-1]+1 if starts else 0
        while pos<len(lines) and not re.match(r"^"+re.escape(n)+r"(?=\s|[.({:\[]|$)",lines[pos]):
            pos+=1
        if pos>=len(lines):
            raise ValueError("No Lean type found for "+n)
        starts.append(pos)
    if starts[0]!=0:
        raise ValueError("Unexpected text at start of type listing")
    ends = starts[1:] + [len(lines)]
    sigs = {n:"\n".join(lines[i:j]).strip() for n,i,j in zip(names,starts,ends,strict=True)}
    entries = {}
    for mod, ts in by_file.items():
        src = check.source(mod)
        txt = src.read_text(encoding="utf-8-sig")
        ns = re.search(r"^namespace (\S+)",txt,re.M)[1]
        here = []
        for i, s in enumerate(txt.splitlines(),1):
            hit = re.match(r"^(?:@\[[^\]]+\]\s+)?(?:theorem|lemma)\s+([^\s(:]+)",s)
            if hit:
                name = ns+"."+hit[1]
                here.append(name)
                entries[name] = (src.as_posix(),i)
        if ts!=here:
            raise ValueError("Cannot locate declarations in "+str(src))
    if list(entries)!=names:
        raise ValueError("Missing or duplicated source location")
    out = ["# 具名定理索引","",
           f"共 {len(names)} 条。每个类型签名由 Lean 直接输出。链接给出原始文件和行号，公理记录来自本次 `#print axioms`。","",
           "[返回复核说明](README.md) · [中文证明稿](proof.pdf) · [纯文本签名](logs/statements.txt) · [公理报告](logs/Audit.txt)","",
           "## 公理汇总","","| 依赖 | 定理数 |","| --- | --- |"]
    out.extend(f"| {d} | {n} |" for d,n in Counter(deps.values()).most_common())
    out.extend(["","## 速查",""])
    priorities = ["Package","SurveyLevels","DirectedLevels","SurveyCapacity","Survey","Capacity",
                  "Extremes","Levels","Penalty","BlockCount","Blocks","Equality","Gap","Optimal","Strict"]
    ordered = priorities+[m for m in by_file if m not in priorities]
    for i in range(0,len(ordered),6):
        out.append(" · ".join(f"[{m}](#{m.lower()})" for m in ordered[i:i+6]))
        out.append("")
    for mod in ordered:
        out.extend(["## "+mod,""])
        for n in by_file[mod]:
            src,line = entries[n]
            out.extend(["### "+n,"",f"[{src} 第 {line} 行]({src}#L{line})　公理依赖为 {deps[n]}",
                        "","~~~lean",sigs[n],"~~~",""])
    Path("THEOREMS.md").write_text("\n".join(out),encoding="utf8",newline="\n")
    print("Indexed",len(entries),"theorems in",len(by_file),"modules")


if __name__=="__main__":
    main()
