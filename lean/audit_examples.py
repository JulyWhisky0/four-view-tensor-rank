"""Independent checks on literal local tables, using exact fractions only.

This file uses the older convention D=(a,b,c), in contrast to the final-axis
permutation in Lean. It imports neither the Lean code nor the data generator.
Every table used here has at most one nonzero output per internal edge pair.
"""
from collections import defaultdict
import csv
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def project(t):
    a, b, c, j = t
    return (b,c,j), (a,c,j), (a,b,j), (a,b,c)


def put(table, key, site, weight=1):
    check(key not in table, f"ambiguous address {key}")
    check(weight > 0 and isinstance(weight, (Q, int)), "not a positive rational")
    table[key] = site, Q(weight)


def contract(d, l, routes):
    """Sum the original four factors in A,B,C,D order on the actual edges."""
    out = defaultdict(Q)
    for horizontal, (A,B,C,D) in routes:
        for table, shape in zip((A,B,C,D), ((d,l),(l,d),(d,l),(l,d))):
            for i, j in table:
                check(0 <= i < shape[0] and 0 <= j < shape[1], "bond too small")
        for i,j in product(range(d),repeat=2):
            for k in range(l):
                if (i,k) not in A or (k,j) not in (B if horizontal else D):
                    continue
                a, u = A[i,k]
                for z in range(l):
                    if (j,z) not in C or (z,i) not in (D if horizontal else B):
                        continue
                    c, w = C[j,z]
                    if horizontal:
                        b, v = B[k,j]
                        h, x = D[z,i]
                    else:
                        b, v = B[z,i]
                        h, x = D[k,j]
                    out[a,b,c,h] += u*v*w*x
    return dict(out)


def small_route(groups, horizontal=True, weights=None):
    """d=2. Multiplying 1/n on one side by 1 on the other avoids square roots."""
    A,B,C,D = {},{},{},{}
    address = 0
    for (i,j), block in zip(product(range(2),repeat=2),groups,strict=True):
        for label in block:
            a,b,c,h = project(label)
            value = weights[label] if weights is not None else Q(1,len(block))
            put(A,(i,address),a,value)
            put(C,(j,address),c)
            put(B,(address,j if horizontal else i),b)
            put(D,(address,i if horizontal else j),h)
            address += 1
    return horizontal,(A,B,C,D)


def losses(reference, candidate):
    keys = set(reference) | set(candidate)
    error = sum(reference.get(x,0) != candidate.get(x,0) for x in keys)
    energy = sum((reference.get(x,0)-candidate.get(x,0))**2 for x in keys)
    return error, energy


def weighted():
    labels = list(product(range(2),repeat=4))[:6]
    w = dict(zip(labels,[9,7,5,4,2,1],strict=True))
    T = {project(p):x for p,x in w.items()}
    Y = contract(2,4,[small_route([[p] for p in labels[:4]],True,w)])
    moved = labels[:3] + [labels[4]]
    Z = contract(2,4,[small_route([[p] for p in moved],False,{**w,labels[4]:4})])
    check(losses(T,Y)==(2,5) and losses(T,Z)[1]==21, "weighted losses")
    check(losses(Y,Z)[1]==32 and Q(21-5,32)==Q(1,2), "sharp factor")
    print("Six weighted labels | best sample loss 5 | moved loss 21 | ratio 1/2")


def penalty(e):
    return e*e + e + 1 if e else 0


def small(directions, reject):
    labels = list(product(range(2),repeat=4))
    live = [p for p in labels if all(site not in bad
            for site,bad in zip(project(p),reject,strict=True))]
    T = {project(p): 1 for p in live}
    N = len(T)
    R = 4*len(directions)
    check(N>R,"empty small example")
    levels = defaultdict(set)
    forms = 0
    for t in combinations_with_replacement(range(N-R+1), R):
        count = R + sum(t)
        if count>N:
            continue
        groups, pos = [], 0
        for e in t:
            groups.append(live[pos:pos+e+1])
            pos += e+1
        routes = [small_route(groups[4*i:4*(i+1)],h) for i,h in enumerate(directions)]
        Y = contract(2,16,routes)
        check(all(not any(site in bad for site,bad in zip(x,reject,strict=True))
              for x in Y), "invalid query left nonzero")
        E,F = losses(T,Y)
        k = len(set(T) & set(Y))
        check((k,E,F)==(count,N-R+sum(map(penalty,t)),N-R),f"block {t}")
        levels[k].add(E)
        forms += 1
    all_levels = sorted(set.union(*levels.values()))
    check(all_levels[:2]==[N-R,N-R+3],"first gap")
    check(all_levels[-1]==(N-R+1)**2,"global maximum")
    for k in range(R,N+1):
        a,b = divmod(k-R,R)
        lo = N-R+(R-b)*penalty(a)+b*penalty(a+1)
        hi = N-R+penalty(k-R)
        check((min(levels[k]),max(levels[k]))==(lo,hi),"endpoints")
    name = "".join("H" if h else "V" for h in directions)
    print(f"Small {name} | N={N} R={R} | {forms} sorted profiles | Hamming levels {all_levels}")


def survey_mask():
    """Shoelace determinants on the original, untranslated CSV coordinates."""
    cameras = (9,12,14,15)
    tables = {}
    with (ROOT/"data/tracks.csv").open(encoding="utf8",newline="") as f:
        for row in csv.DictReader(f):
            idx = (int(row["camera"]),int(row["absent_camera"]),int(row["label_0based"]))
            xy = tuple(Q(row[k])*10**8 for k in ("x","y"))
            check(idx not in tables and all(z.denominator==1 for z in xy), "CSV literal")
            tables[idx] = tuple(map(int,xy))
    check(len(tables)==408,"missing CSV observation")
    invalid = set()
    reject = []
    for r,cam in enumerate(cameras):
        other = [j for j in cameras if j!=cam]
        bad = set()
        for triple in product(range(34),repeat=3):
            (a,b),(c,d),(e,f) = [tables[cam,j,i] for j,i in zip(other,triple,strict=True)]
            if abs(a*d+c*f+e*b-b*c-d*e-f*a) < 10**17:
                bad.add(triple)
                invalid.update(triple[:r]+(j,)+triple[r:] for j in range(34))
        reject.append(bad)
    check([len(s) for s in reject]==[15,10,30,17] and len(invalid)==2414,"determinants")
    return 34**4-len(invalid),reject


def survey_route(horizontal, mixed):
    """Construct the d or d+1 state tables. Route 0 is H, route 1 is V."""
    A,B,C,D = {},{},{},{}
    m = 0 if horizontal else 1
    s, t = (Q(3,5),Q(4,5)) if mixed and horizontal else (Q(1),Q(0))
    for i in range(34):
        put(A,(i,i),(0,i,m))
        put(C,(i,i),(i,0,m))
        for j in range(34):
            a,b,c,h = project((j,0,i,m))
            check((a,c)==((0,i,m),(j,0,m)),"panel map")
            if horizontal:
                value = s if (i,j)==(0,0) else 1
                put(B,(i,j),b,value)
                put(D,(j,i),h,value)
            else:
                put(D,(i,j),h)
                put(B,(j,i),b)
    if t:
        a,b,c,h = project((0,0,0,2))
        put(A,(0,34),a)
        put(B,(34,0),b,t)
        put(C,(0,34),c)
        put(D,(34,0),h,t)
    return horizontal,(A,B,C,D)


def actual():
    N,bad = survey_mask()
    check(N==1333922,"BAL support")
    for strong in (34,35,1156):
        mixed = strong!=34
        routes = [survey_route(True,mixed),survey_route(False,mixed)]
        out = contract(34,strong,routes)
        check(all(all(site not in s for site,s in zip(q,bad,strict=True))
              for q in out),"nonzero invalid cell")
        # Recover a,b,c,j from B,A and check the other projections independently.
        target_at = {q:int(project((q[1][0],)+q[0])==q) for q in out}
        hits = sum(target_at.values())
        E,F = losses(target_at,out)
        E += N-hits
        F += N-hits
        check(hits==2312+int(mixed) and E==1331610+3*int(mixed) and F==1331610,
              "BAL ring contraction")
        if mixed:
            p = project((0,0,0,0))
            q = project((0,0,0,2))
            cells = [out[p],out[q],out[p[:2]+q[2:]],out[q[:2]+p[2:]]]
            check(cells==[Q(9,25),Q(16,25),Q(12,25),Q(12,25)],"mix amplitudes")
        print(f"BAL H+V | L={strong} | nonzero={len(out)} | hits={hits} | E={E} | F={F}")
    a,b = divmod(N,2312)
    lo = (2312-b)*a*a + b*(a+1)**2
    hi = (N-2312+1)**2
    check((lo,hi)==(769614242,1773187855321),"all-hit endpoint arithmetic")
    print(f"All-hit endpoint arithmetic | {lo} and {hi} | unrestricted finite L")


if __name__=="__main__":
    weighted()
    for dirs in ((True,),(False,),(True,False)):
        small(dirs,[set() for _ in range(4)])
    small((True,False),[{(0,0,0)},{(0,1,1)},set(),{(1,1,0)}])
    actual()
    print("PASS: rational examples and integer checks")
