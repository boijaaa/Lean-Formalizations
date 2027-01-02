"""Local tests on the two factors of the thirteenth division polynomial."""
from flint import nmod_poly, fmpz, nmod
from math import gcd
import sys
D=474553
G=[256,1024,1536,52,13]
H=[281474976710656,-24910535438893056,-303412432708042752,406467458556231680,-6887799332737646592,-25187330344360083456,-28452525217635368960,-10852351753819521024,15446902871370498048,46298155061690236928,57973335878862372864,35813418871969284096,9776627699886850048,1191680676760387584,472828897168195584,344380478553325568,121029686398550016,6610532017029120,-1077702546747392,-23075597005824,175466992128,-7138425088,-12775008,22992,1]

def need(b):
    if not b: raise ArithmeticError('invalid certificate')

def prime(p):
    return bool(fmpz(p).is_prime())

def plus(P,Q,p):
    if P is None: return Q
    if Q is None: return P
    x,y=P
    a,b=Q
    if x==a:
        if (y+b)%p==0: return None
        s=3*x*x*pow(2*y,-1,p)%p
    else: s=(y-b)*pow(x-a,-1,p)%p
    u=(s*s-x-a)%p
    return (u,(s*(x-u)-y)%p)

def times(k,P,p):
    R=None
    for i in bin(k)[2:]:
        R=plus(R,R,p)
        if i=='1':R=plus(R,P,p)
    return R

def start(p):
    return (78*D%p, D**2%p)

def guess(p):
    # Search only. The result is independently verified.
    if p%3==2: return p+1
    t=int(nmod(p-3,p).sqrt())
    r=min(t,p-t)
    a=p
    while r*r>p: a,r=r,a%r
    if r%3==2:r=-r
    a=2*r
    return p+1-a if pow(D,(p-1)//2,p)==1 else p+1+a

def find_order(p):
    h=guess(p)
    Q=start(p)
    if times(h,Q,p) is not None:return None
    for r,e in fmpz(h).factor():
        r=int(r)
        while h%r==0 and times(h//r,Q,p) is None:h//=r
    return h

def verify_order(p,h):
    Q=start(p)
    need(h>0 and times(h,Q,p) is None)
    for q,_ in fmpz(h).factor():
        need(times(h//int(q),Q,p) is not None)

def options(l):
    for c in range(2,642,2):
        p=l*c+1
        if not prime(p) or (6*13*D)%p==0:continue
        h=find_order(p)
        if h is None or h%13==0:continue
        if h%8 and h%9 and (gcd(h,6)!=1 or pow(13,6*c,p)==1):continue
        yield p,h

def candidates(l,p):
    c=(p-1)//l
    A=nmod_poly(G,p); B=nmod_poly(H,p)
    T=B**c - A**(6*c)
    X=nmod_poly([0,1],p)
    need(T.degree()>0)
    R=T.gcd(X.pow_mod(p,T)-X)
    V=[int(y) for y,e in R.roots()]
    need(len(V)==R.degree() and len(set(V))==len(V) and all(not T(y) for y in V))
    return V,A,B

def check(l,p,h):
    need(l>=5 and l!=13 and prime(l) and prime(p) and (p-1)%l==0 and (6*13*D)%p!=0)
    need(h%13 and (gcd(h,6)>1 or pow(13,6*((p-1)//l),p)!=1))
    verify_order(p,h)
    V,A,B=candidates(l,p)
    scale=pow(D,-1,p)
    c=(p-1)//l
    out=[len(V)]
    points=[]
    for u in V:
        if (not A(u)) or (not B(u)):continue
        v=(u+1)*pow(D,3,p)%p
        if pow(v,(p-1)//2,p)==p-1:continue
        y=int(nmod(v,p).sqrt())
        xs=nmod_poly([-u,0,0,1],p).roots()
        expected=1 if u==0 or p%3==2 else (3 if pow(u,(p-1)//3,p)==1 else 0)
        need(len(xs)==expected and len({int(t) for t,_ in xs})==expected)
        for t,_ in xs:
            need(pow(int(t),3,p)==u)
            Z=(int(t)*D%p,y)
            if (h%2==0 and times(h//2,Z,p) is None) or (h%3==0 and times(h//3,Z,p) is None):continue
            if times(h,Z,p) is not None:continue
            if h%2==0 and times(h//2,Z,p)!=times(h//2,start(p),p):continue
            if h%3==0:
                R=times(h//3,Z,p)
                if R[0]!=times(h//3,start(p),p)[0]:continue
            points.append(Z)
    out.append(len(points))
    for i in range(1,20):
        if not points:break
        new=[]
        for Z in points:
            Z=times(13,Z,p)
            need(Z is not None)
            u=pow(Z[0]*scale,3,p)
            if A(u) and B(u) and pow(int(B(u)),c,p)==pow(int(A(u)),6*c,p):
                new.append(Z)
        points=new
        out.append(len(points))
    return out

def solve(l):
    for p,h in options(l):
        s=check(l,p,h)
        if len(s)<=3 and s[-1]==0:return (l,p,h,*s)
    raise RuntimeError

def run():
    from multiprocessing import Pool
    lo,hi,workers=map(int,sys.argv[1:])
    ls=[i for i in range(lo,hi+1) if i!=13 and prime(i)]
    with Pool(workers) as pool:
        for row in pool.imap(solve,ls,chunksize=5):
            print(*row,flush=True)
if __name__=='__main__': run()
