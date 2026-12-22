"""Independent exact polynomial checks. Requires SymPy. No floating point."""
import sympy as s
from itertools import product, permutations
def zero(expr):
    assert s.simplify(expr)==0, expr

# Matrix identities in the saturation proof, including noncommuting factors.
A,B,C,D,F,G,P,Q=s.symbols('A B C D F G P Q',commutative=False)
res1=C+D*F-P*(A+B*F)
res2=C+D*G-Q*(A+B*G)
assert s.expand((D-P*B)*(F-G)-(P-Q)*(A+B*G)-res1+res2)==0

# Homogeneous factors for distinct edges. Cases of shared i, shared j, neither.
# Irreducibility verified here only for q=2,3. General proof is in the manuscript.
for q in (2,3):
    def vec(name):return s.Matrix(q,q,s.symbols(name+'0:'+str(q*q)))
    x,y,z,w=[vec(name) for name in 'xyzw']
    def det(x,z):return x.multiply_elementwise(z).det().expand()
    a=det(x,z)
    assert s.Poly(a).is_irreducible
    for b in (det(y,z),det(x,w),det(y,w)):
        assert s.gcd(a,b)==1
    print("PASS generic Hadamard determinant primitive and irreducible, block size",q)

# CAT(0) convexity for two interpolations. The two positive free parameters
# are u=sqrt(x*y), v=sqrt(x/y). Thus x=u*v, y=u/v.
u,v,a,b,c,l,e,f=s.symbols('u v a b c l e f',positive=True)
x,y=u*v,u/v
t,j=x/(1+x),y/(1+y)
g=(1-t)*(1-j)*a*a+t*(1-j)*b*b+t*j*c*c+(1-t)*j*l*l
h=t*(1-t)*e*e+j*(1-j)*f*f
scale=(1+x)*(1+y)/u
zero(scale*g-a*a/u-b*b*v-c*c*u-l*l/v)
zero(scale*g-2*a*c-2*b*l-(a-c*u)**2/u-(b*v-l)**2/v)
zero(scale*h-2*e*f-(v*(1+y)*e-(1+x)*f)**2/(v*(1+x)*(1+y)))
zero((a+c)**2+(b+l)**2-(e+f)**2-
     (a*a+b*b+c*c+l*l-e*e-f*f)-2*(a*c+b*l-e*f))
print("PASS two-point CAT inequality -> diagonal bound: exact square identities")

# Verify upper envelopes, derivative factorization, endpoints.
t,g,L=s.symbols('t g L',positive=True)
s0=4-s.sqrt(8+t**2)
zero((4-2*s0)**2-2*(s0*s0+t*t))
zero(4-3*s0-(3*s.sqrt(8+t*t)-8))
zero((4-t)**2-(8+t*t)-8*(1-t))
for a in (s.sqrt(2),s.Integer(3)):
    b=a*a-1
    y=a*t/s.sqrt(b+t*t)
    zero(1-y*y-b*(1-t*t)/(b+t*t))
    zero(s.diff(s.atanh(y),t)-a/((1-t*t)*s.sqrt(b+t*t)))
    zero(s.diff((1-t*t)*s.sqrt(b+t*t),t)-t*(1-2*b-3*t*t)/s.sqrt(b+t*t))
    obj=a*s.sqrt(b+t*t)-s.log(s.exp(L*t)+s.exp(-L*t))/L
    zero(s.diff(obj,t)-y+s.tanh(L*t).rewrite(s.exp))
    offset=1 if b==1 else 8
    zero((a*s.sqrt(b+t*t)-offset).subs(t,1)-1)
print("PASS derivative and endpoint identities")

# Orthogonal-complement improvement, with w=sqrt(u-a).
w,q=s.symbols('w q',positive=True)
zero(q*w*w-s.Rational(3,2)*w+s.Rational(9,16)/q-q*(w-s.Rational(3,4)/q)**2)
# Finite audit of active downsets (Ferrers diagrams) in the one-block proof.
from itertools import combinations_with_replacement
count=0
for n in range(1,10):
    for lens in combinations_with_replacement(range(n+1),n):
        assert sum(lens)>=sum(i>0 for i in lens)+max(lens)-1
        count+=1
print("PASS square completion and",count,"Ferrers diagrams")

