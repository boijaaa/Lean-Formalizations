"""Independent decomposition of each finite field test with degree <=24.
Checks only the table and the observations, with no choice of search primes."""
from math import gcd,isqrt
from multiprocessing import Pool
from pathlib import Path
from collections import Counter
from flint import fmpz,nmod_poly,nmod
from split import G,H,D,need,plus,times,start,prime,verify_order
import identity
import sys

def audit(row):
    l,p,h,n,*cnt=row
    need(5<=l and l!=13 and prime(l) and prime(p) and (6*13*D)%p and (p-1)%l==0)
    c=(p-1)//l
    verify_order(p,h)
    need(h%13 and (gcd(h,6)!=1 or pow(13,6*c,p)!=1))
    # List c distinct roots of unity, which exhaust Z^c=1.
    roots=[int(y) for y,_ in (nmod_poly([0,1],p)**c-1).roots()]
    need(c==len(set(roots)) and all(pow(z,c,p)==1 for z in roots))
    gm=nmod_poly(G,p)
    hm=nmod_poly(H,p)
    q=gm**6
    S=set()
    X=nmod_poly([0,1],p)
    for z in roots:
        T=hm-z*q
        need(0<T.degree()<=24)
        # Compute the entire square-free linear part, not just sampled roots.
        A=T.gcd(X.pow_mod(p,T)-X)
        C={int(y) for y,_ in A.roots()}
        need(len(C)==A.degree() and all(not T(y) for y in C))
        S.update(C)
    need(len(S)==n)
    P=start(p)
    h2=times(h//2,P,p) if h%2==0 else None
    h3=times(h//3,P,p) if h%3==0 else None
    scale=pow(D,-1,p)
    total=left=0
    for u in S:
        need(gm(u) and hm(u))
        cube=nmod_poly([-u,0,0,1],p)
        T=cube.gcd(X.pow_mod(p,cube)-X)
        values={int(r) for r,_ in T.roots()}
        need(len(values)==T.degree() and all(pow(v,3,p)==u for v in values))
        if not values:continue
        y2=(u+1)*D**3%p
        if y2 and pow(y2,(p-1)//2,p)!=1:continue
        y=int(nmod(y2,p).sqrt())
        need(y*y%p==y2)
        for t in values:
            Z=(t*D%p,y)
            if h2 and times(h//2,Z,p)!=h2: continue
            if h3:
                Z3=times(h//3,Z,p)
                if not Z3 or Z3[0]!=h3[0]:continue
            if times(h,Z,p) is not None:continue
            total+=1
            # Independent check using 12 additions and scalar polynomial values.
            A=Z
            for _ in range(12):A=plus(A,Z,p)
            need(A is not None)
            v=pow(A[0]*scale,3,p)
            g=sum(x*pow(v,i,p) for i,x in enumerate(G))%p
            f=sum(x*pow(v,i,p) for i,x in enumerate(H))%p
            need(g and f)
            if pow(g,6*c,p)==pow(f,c,p):left+=1
    need(cnt==([total,left] if total else [0]) and not left)
    return len(cnt),bool(total and p%3==2 and p+1==h)

