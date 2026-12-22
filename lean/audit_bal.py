"""Optional independent check from the original BAL observations to the CSV.
No network access unless --download is requested. Does not modify the CSV.
"""
import argparse
import bz2
from csv import DictReader
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import urllib.request

ROOT = Path(__file__).resolve().parent
URL = "https://grail.cs.washington.edu/projects/bal/data/ladybug/problem-49-7776-pre.txt.bz2"
DIGEST = "1ccb15701a92a8ad909d30860a0108cd3f2d7916c1ecf2851e59a6198b9de6b0"
CAMERAS = 9,12,14,15

def require(value, why):
    if not value:
        raise ValueError(why)

def raw(args):
    candidates = ([args.file] if args.file else
        [ROOT/"data/bal.bz2",ROOT.parent/"ATG-Survey/bal.bz2"])
    for path in candidates:
        if path.is_file():
            return path.read_bytes()
    if args.download and not args.file:
        with urllib.request.urlopen(URL,timeout=60) as f:
            return f.read()
    raise FileNotFoundError("Specify the BAL .bz2 archive or use --download")

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("file",type=Path,nargs="?")
    p.add_argument("--download",action="store_true")
    archive = raw(p.parse_args())
    require(sha256(archive).hexdigest()==DIGEST,"BAL SHA256")
    lines = iter(bz2.decompress(archive).decode("ascii").splitlines())
    nc,np,no = map(int,next(lines).split())
    require((nc,np,no)==(49,7776,31843),"BAL dimensions")
    obs = [{} for _ in range(nc)]
    for _ in range(no):
        i,j,x,y = next(lines).split()
        i,j = int(i),int(j)
        require(0<=i<nc and 0<=j<np and j not in obs[i],"duplicate or invalid observation")
        obs[i][j] = Fraction(x),Fraction(y)
    # Same specified ranking as the earlier study. Use bitsets to check all quartets.
    masks = [sum(1<<v for v in o) for o in obs]
    best = None
    tested = 0
    for ids in combinations(range(nc),4):
        a,b,c,d = [masks[i] for i in ids]
        common = a & b & c & d
        sizes = tuple((mask ^ common).bit_count() for mask in
                      (b & c & d, a & c & d, a & b & d, a & b & c))
        score = (min(sizes),sum(sizes),ids,sizes,common.bit_count())
        if best is None or score>best:
            best=score
        tested += 1
    require(best==(34,274,CAMERAS,(95,34,36,109),225),"quartet ranking changed")
    # Rebuild the selected tracks via sorted point numbers, retaining exact rational coordinates.
    expected = {}
    for absent in CAMERAS:
        seen = [i for i in CAMERAS if i!=absent]
        ids = sorted(set.intersection(*(set(obs[i]) for i in seen))-set(obs[absent]))[:34]
        for label,point in enumerate(ids):
            for cam in seen:
                expected[absent,label,point,cam]=obs[cam][point]
    with (ROOT/"data/tracks.csv").open(encoding="utf8",newline="") as f:
        for row in DictReader(f):
            key=tuple(int(row[k]) for k in ("absent_camera","label_0based","point_id","camera"))
            pair=Fraction(row["x"]),Fraction(row["y"])
            require(expected.pop(key)==pair,f"mismatch {key}")
    require(not expected,"missing observations")
    print(f"BAL OK | {tested} quartets | {CAMERAS} | 408 observations matched as exact rationals")
    print("BAL SHA256",DIGEST)

if __name__=="__main__":
    main()
