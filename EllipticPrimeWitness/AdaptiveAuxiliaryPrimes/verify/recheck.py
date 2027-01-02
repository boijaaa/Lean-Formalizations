"""Finite checks complementing the Lean proof. Requires python-flint==0.9.0."""
from split import *
from audit_rows import audit
from math import gcd
from ell_local import psi_evaluator
from pathlib import Path
l=686947
a,b=10991153,230814193
j=274103038745861
need(j==13**6*31*1831859 and gcd(j,6)==1)
need(prime(l) and a==16*l+1 and b==336*l+1)
need(all(not prime(c*l+1) for c in range(1,16)))
for p,h in [(a,a+1),(b,31)]:
    need(prime(p))
    verify_order(p,h)
    print('observer',p,'period',h,'sample residue',j%h)
    point=times(j,start(p),p)
    if p==a:
        need(point[0]*pow(D,-1,a)%a==2 and times(13,point,p)==point)
        u=8
        g=sum(x*u**i for i,x in enumerate(G))%p
        f=sum(x*u**i for i,x in enumerate(H))%p
        need(g!=0 and f==pow(g,6,p))
    else:
        need(point is None and pow(13,6*336,p)!=1)
        # Evaluate the ratio on all classes in the true period.
        for r in range(h):
            Z=times(r,start(p),p)
            if Z is None:g,f=13,1
            else:
                u=pow(Z[0]*pow(D,-1,p),3,p)
                g=sum(x*pow(u,i,p) for i,x in enumerate(G))%p
                f=sum(x*pow(u,i,p) for i,x in enumerate(H))%p
            need(g and f and pow(f,336,p)!=pow(g,6*336,p))
        print('classes rejected',h,'of',h,'character of 13:', pow(13,6*336,p))
for l in [252293,1117301,1766057,3063569,3928577]:
    row=solve(l)
    print('audited',row,audit(row)[0],'stage(s)')
    u=(l+1)//6
    A=0
    while 13**(A+1)<=4*l+1:A+=1
    n=l*u*13**A
    print('previous sample',n,'first residue',n%row[2])
print('done')

# A level in the arithmetic progression, checking both factors at the level itself.
l=17035503593
need(prime(l) and l==2847317+997*17083908)
need([c for c in range(1,141) if prime(l*c+1)]==[126,140])
s=536619084049
u=(l+1)//6
q=126*l+1
r=140*l+1
j=l*u*s*13**11
need(gcd(j,6)==1 and 13**12>2*r+1 and gcd(s,6)==1)
verify_order(q,2*s)
Z=times(j,start(q),q)
need(Z==((-D)%q,0) and times(13,Z,q)==Z)
need(sum(x*(-1)**i for i,x in enumerate(G))**7==
     sum(x*(-1)**i for i,x in enumerate(G))*sum(x*(-1)**i for i,x in enumerate(H)))
print('large',l,j,q,r)
row=solve(l)
need(row==(l,r,1192485251511,120,20,0))
print('audited',row,audit(row)[0],'stage(s)')
sys.setrecursionlimit(6000)
mod=l**2
w=psi_evaluator(mod)
for i in range(20):
    n=13**i*j
    V=w(n)**2%mod
    U=(78*V-4*D*w(n-1)*w(n+1))%mod
    F=w(13*n)*pow(w(n),-1,mod)%mod
    g=sum(x*pow(U,3*t,mod)*pow(V,12-3*t,mod) for t,x in enumerate(G))%mod
    h=sum(x*pow(U,3*t,mod)*pow(V,72-3*t,mod) for t,x in enumerate(H))%mod
    need(g*h%mod==F and pow(g,l-1,mod)==pow(h,l-1,mod)==1)
print('level squared, 20 stages, both factors passed')
def character(n):
    x=times(n,start(r),r)[0]*pow(D,-1,r)%r
    g=int(nmod_poly(G,r)(x**3%r))
    h=int(nmod_poly(H,r)(x**3%r))
    return pow(h*pow(g,-6,r)%r,140,r)
need(character(j)==1029298997393 and character(13*j)==1418227811789)
print('new characters',character(j),character(13*j))

# All character primes through the first successful one-stage observation.
def case(c,expected_h,short=None,sizes=None):
    q=c*l+1
    h=expected_h
    need(prime(q) and h%13 and gcd(q,D*78)==1)
    verify_order(q,h)
    chi=pow(13,6*c,q)
    if short is not None:
        m=h//short
        need(h%short==0 and gcd(m,6)==1)
        Z=times(m,start(q),q)
        need(Z is not None and times(13,Z,q)[0]==Z[0])
        x=Z[0]*pow(D,-1,q)%q
        g=sum(v*pow(x,3*i,q) for i,v in enumerate(G))%q
        f=sum(v*pow(x,3*i,q) for i,v in enumerate(H))%q
        need(g and f and pow(f*pow(g,-6,q),c,q)==1)
        print('all stages survive',c,q,h,short,m,'x',x,'infinity factor',chi)
    else:
        need(q%3==2 and sizes and check(l,q,h)==sizes)
        print('full',c,q,h,sizes,'double checked',audit((l,q,h,*sizes))[0])
        if sizes[1]:
            need(h*2==q+1 and (h%2==1 or (h%8==4 and gcd(h//4,2)==1)))
need([c for c in range(1,267) if prime(l*c+1)]==[126,140,162,230,252,266])
case(126,1073238168098,short=2)
case(140,1192485251511,sizes=[120,20,0])
case(162,689937233923,short=7)
case(230,1959082913196,sizes=[219,19,0])
case(252,306639014906,short=2)
case(266,87143152995,sizes=[268,0])
print('all checks passed')
