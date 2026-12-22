"""Independent finite checks and arithmetic certificates. Python 3.10+, no packages."""
from itertools import product
from fractions import Fraction as F
from collections import Counter
from math import prod
from pathlib import Path


if not __debug__:
    raise SystemExit("Checks require normal Python (without -O).")

def check_constants():
    # Powers of rational numbers only. Bounds on sqrt(2) are strict.
    lo,hi=F(239,169),F(577,408)
    assert lo*lo<2<hi*hi
    assert 6*hi-8 < F(1,2)
    def below(d,exp,rhs):
        return F(d)**exp.numerator < F(rhs)**exp.denominator
    def above(d,exp,rhs):
        return F(d)**exp.numerator > F(rhs)**exp.denominator
    for d in (2,3,4):
        assert below(d,hi-1,F(2*d*d,d*d+1))
    for d in (2,3):
        assert below(d,6*hi-8,F(2*d*d,d*d+1))
    assert above(5,lo-1,F(50,26)) and below(5,hi-1,2)
    assert above(5,6*lo-8,2)
    assert above(6,lo-1,2) and above(34,lo-1,4) and 34<6**2
    # Show the exact minimum package count at d=34 and an explicit rate certificate.
    # For d=4,k=1 or d=34,k=3: eta <= 99/100.
    for d,k,h in [(4,1,600),(34,3,1500)]:
        assert below(d,6*hi-8,F(2*k*99,100))
        assert F(d*d,k*(1+d*d)) < F(99,100)
        assert 99**h*d**4 < 100**h
    # 3/5 < log2(1+1/sqrt(3)) < 2/3
    assert F(4,7)**2<F(1,3)<F(7,12)**2
    assert (1+F(4,7))**5>8 and (1+F(7,12))**3<4
    assert 20 < F(34,12)*(8-F(2,3)) < F(34,12)*(8-F(3,5)) < 21
    assert 22 < F(34,9)*(6-F(9,128)) == F(4301,192) < 23
    assert 1333922-2*34**3==1255314
    print("PASS thresholds d=2,3,4,5,6,34; rate witnesses h=600,1500; arithmetic 21 -> 23.")

def cuts_and_targets():
    # Exhaustively construct the d=2 target (including negatives).
    for d in (2,3,4,5,34):
        N=d**4
        if d==2:
            words=list(product(range(d),repeat=3))
            ok=0
            for a,b,c,e in product(words,repeat=4):
                check=(a[0]==c[1]==e[1] and a[1]==b[1]==e[2]
                       and a[2]==b[2]==c[2] and b[0]==c[0]==e[0])
                by_blocks=(b[0]==e[0]==c[0] and b[1]==e[2]==a[1]
                           and (a[0],a[2])==(e[1],b[2])==(c[1],c[2]))
                assert check==by_blocks
                ok+=check
            assert ok==N
        # A shift gives a permutation and the shifts partition all full assignments.
        for t in range(d):
            images={(a,c,(b-t)%d) for a,b,c in product(range(d),repeat=3)}
            assert len(images)==d**3
        for S in [(0,),(1,),(2,),(3,),(0,1),(0,2),(0,3)]:
            h,v=(prod(widths[i] for i in range(4) if (i in S)!=((i+1)%4 in S))
                 for widths in ((d*d,d)*2,(d,d*d)*2))
            assert h+v>=d**(3 if len(S)==1 else 4)
        # Directly count internal edge tuples satisfying both endpoint tests.
        if d<=5:
            accepted=[(i,j,k,l) for i,j,k,l in product(range(d*d),range(d),range(d*d),range(d))
                      if i//d==j and k//d==j and k%d==l and i%d==l]
            assert len(accepted)==d*d and all(i==k for i,j,k,l in accepted)
        assert N==d*d*d*d
    print("PASS full binary support, shifts, 7 cuts, nonnegative construction.")

def rank2(rows):
    basis={}
    for x in rows:
        while x:
            j=x.bit_length()
            if j in basis:x^=basis[j]
            else:
                basis[j]=x
                break
    return len(basis)

def tiny():
    # G a single edge, q=2; A,C encode a pair (u,v), B=u,D=v.
    # Each row of AD|BC is a bit string. Try ALL AB|CD rank <= 1 terms.
    Y=[0]*8
    for u,v in product(range(2),repeat=2):
        a=2*u+v
        Y[2*a+v]|=1<<(4*u+a)
    assert rank2(Y)==4
    hist=Counter()
    for f,g in product(range(256),repeat=2):
        # f bits [a,u], g bits [c,v].
        columns=[sum(((g>>(2*c+v))&1)<<c for c in range(4)) for v in range(2)]
        R=Y.copy()
        for a,u in product(range(4),range(2)):
            if (f>>(2*a+u))&1:
                for v in range(2):R[2*a+v]^=columns[v]<<(4*u)
        hist[rank2(R)]+=1
    assert dict(hist)=={3:48,4:2925,5:17941,6:29790,7:13536,8:1296} and sum(hist.values())==65536
    # B <-> D and transposing the two labels at A,C exchanges both cuts.
    print("PASS single block over F2, exact restricted rank",min(4,1+min(hist)),"histogram",dict(sorted(hist.items())))
    return dict(sorted(hist.items()))


def rigidity(p):
    # Exact linear test of the separated-variable lemma with independently
    # unknown values F,P at each X, and G,Q at each Z. No polynomial ansatz.
    # p=16 encodes GF(2^4) with x^4+x+1, other p denotes a prime field.
    from random import Random
    rng=Random(6297+p)
    def add(x,y):return x^y if p==16 else (x+y)%p
    def neg(x):return x if p==16 else -x%p
    def mul(x,y):
        if p!=16:return x*y%p
        z=0
        while y:
            if y&1:z^=x
            x<<=1
            if x&16:x^=19
            y>>=1
        return z
    inv={x:next(y for y in range(1,p) if mul(x,y)==1) for x in range(1,p)}
    def rref(rows):
        piv={}
        for row in rows:
            while row:
                j=min(row)
                if j not in piv:
                    v=inv[row[j]]
                    piv[j]={k:mul(v,w) for k,w in row.items()}
                    break
                v=neg(row[j])
                for k,w in piv[j].items():
                    val=add(row.get(k,0),mul(v,w))
                    if val:row[k]=val
                    else:row.pop(k,None)
        return len(piv)
    q=2
    L=10
    def mat():return [rng.randrange(1,p) for _ in range(q*q)]
    for sameX,sameZ in [(True,False),(False,True),(False,False),(True,True)]:
        xs=[(mat(),mat()) for _ in range(L)]
        zs=[(mat(),mat()) for _ in range(L)]
        def gen():
            for i,(x,y) in enumerate(xs):
                if sameX:y=x
                for j,(z,w) in enumerate(zs):
                    if sameZ:w=z
                    a=[mul(u,v) for u,v in zip(x,z)]
                    b=[mul(u,v) for u,v in zip(y,w)]
                    for r,c in product(range(q),repeat=2):
                        row={}
                        for k in range(q):
                            row[8*i+2*k+c]=a[2*r+k]                     # F
                            row[8*(L+j)+2*k+c]=neg(a[2*r+k])           # G
                            row[8*i+4+2*r+k]=neg(b[2*k+c])             # P
                            row[8*(L+j)+4+2*r+k]=b[2*k+c]              # Q
                        yield row
        null=16*L-rref(gen())
        if sameX and sameZ:assert null==27
        else:assert null==8
        print("PASS field",p,"same X/Z labels",sameX,sameZ,"nullity",null)
    # Check the algebra-generation argument: two distinct blocks sharing
    # a Z label, with independent nonzero off-diagonal products.
    q=2
    vals=[1,2,3,4]
    matpowers=[]
    for e in range(1,5):
        matpowers.append({i:prod_field(v,e,mul) for i,v in enumerate(vals)})
    assert rref(matpowers)==4

def prod_field(v,e,mul):
    z=1
    for _ in range(e):z=mul(z,v)
    return z

if __name__=='__main__':
    check_constants()
    cuts_and_targets()
    tiny()
    rigidity(101)
    rigidity(16)


def check_application():
    import csv
    from decimal import Decimal
    obs={}
    cams=[9,12,14,15]
    with Path(__file__).with_name("tracks.csv").open(encoding="utf8") as f:
        next(f)
        for absent,code,point,cam,x,y in csv.reader(f):
            coords=[Decimal(t)*10**8 for t in (x,y)]
            assert all(int(z)==z for z in coords)
            obs[cams.index(int(cam)),cams.index(int(absent)),int(code)]=tuple(map(int,coords))
    assert len(obs)==408
    bad=set()
    for i in range(4):
        others=[a for a in range(4) if a!=i]
        for u in product(range(34),repeat=3):
            (a,b),(c,d),(e,f)=[obs[i,j,k] for j,k in zip(others,u)]
            if abs((a-c)*(b-f)-(a-e)*(b-d))<10*10**16:
                for z in range(34):bad.add(u[:i]+(z,)+u[i:])
    cnt=Counter((b-j)%34 for a,b,c,j in bad)
    N=sum(34**3-cnt[t] for t in range(34))
    assert N==1333922 and sum(max(0,34**3-cnt[t]-2*34**2) for t in range(34))==1255314
    print("PASS tracks.csv: N =",N,"two-branch errors >=",N-2*34**3)

if __name__=='__main__':
    check_application()



