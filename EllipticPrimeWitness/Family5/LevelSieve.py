"""Check the per-level congruence certificates in LevelSieve.tsv.
Python 3.9+; standard library only. See LevelSieve.md for the proof."""
from collections import defaultdict
from itertools import count
from math import gcd,isqrt
from pathlib import Path
import sys

D = 78**3 + 1

def require(cond,*info):
    if not cond:
        raise ArithmeticError(info)

def prime(p):
    return p>=2 and all(p%a for a in range(2,isqrt(p)+1))

def sequence(p):
    """Return W_0 through W_{h+6} and the first positive zero index h."""
    x=78*D%p
    y=D**2%p
    b=D**3%p
    W=[0,1,2*y%p,(3*x**4+12*b*x)%p,4*y*(x**6+20*b*x**3-8*b**2)%p]
    h=next((i for i in range(1,5) if not W[i]),0)
    iv=pow(2*y,-1,p)
    for i in count(5):
        k=i//2
        if i%2:
            u=W[k+2]*W[k]**3-W[k-1]*W[k+1]**3
        else:
            u=W[k]*(W[k+2]*W[k-1]**2-W[k-2]*W[k+1]**2)*iv
        W.append(u%p)
        if not h and not u%p:
            h=i
        if h and i>=h+6:
            break
        require(i<=2*p+8)
    return W,h

def f13(x,p):
    """Evaluate psi_13 for y^2 = x^3+1, using the even terms divided by 2y."""
    u3=(3*x**4+12*x)%p
    u4=2*(x**6+20*x**3-8)%p
    z=(4*(x**3+1))**2%p
    u5=(z*u4-u3**3)%p
    u6=u3*(u5-u4**2)%p
    u7=(u5*u3**3-z*u4**3)%p
    u8=u4*(u6*u3**2-u5**2)%p
    return (z*u8*u6**3 - u5*u7**3)%p

def local(ell,p):
    """Group residues b modulo h by the remaining character after the square correction."""
    require(prime(p) and (p-1)%(2*ell)==0 and 6*13*D%p!=0,ell,p)
    W,h=sequence(p)
    require(h>2 and gcd(h,13*ell)==1,h,p)
    alpha=W[h+2]*pow(W[h+1]*W[2],-1,p)%p
    beta=W[h+1]*pow(alpha,-1,p)%p
    require(pow(alpha,h,p)==beta*beta%p)
    require(W[h-1]==-beta*pow(alpha,-1,p)%p)
    require(all(W[h+i]==pow(alpha,i,p)*beta*W[i]%p for i in range(7)))
    c=(p-1)//ell
    gamma=pow(alpha*pow(D,-h,p),84*pow(h,-1,ell)*c,p)
    rows=defaultdict(set)
    for b in range(h):
        if gcd(b,gcd(h,6))!=1:
            continue
        if b==0:
            F=13
        else:
            scale=pow(D,-b*b,p)
            V=W[b]**2*D*scale%p
            X=(78*V-W[b-1]*W[b+1]*scale)%p
            F=f13(X*pow(V,-1,p)%p,p)*pow(V,84,p)%p
        require(F!=0,b,p)
        char=pow(F,c,p)*pow(gamma,-b*b,p)%p
        rows[char].add(b)
    return h,gamma,pow(2,c,p),dict(rows)

def compatible(data):
    """A necessary condition. Discard a class only when no compatible neighbor remains."""
    ds=list(data)
    while True:
        diff=False
        for i,(h,S) in enumerate(ds):
            for m,(t,T) in enumerate(ds):
                if m==i:
                    continue
                g=gcd(h,t)
                if g==1:
                    continue
                A={v%g for v in T}
                if len(A)==g:
                    continue
                U={v for v in S if v%g in A}
                if not U:
                    return False
                if U!=S:
                    S=U
                    ds[i]=(h,U)
                    diff=True
        if not diff:
            return True

def check_level(ell,tests):
    require(prime(ell) and ell>=5 and ell!=13)
    squares=sorted({j*j%ell for j in range(ell)})
    allowed=None
    used=[]
    for p in tests:
        h,gamma,base,rows=local(ell,p)
        used.append(p)
        bases=[pow(base,a,p) for a in range(ell)]
        scales={k:pow(gamma,-k,p) for k in squares}
        if allowed is None:
            allowed={}
            for k in squares:
                scale=scales[k]
                for a in range(ell):
                    S=rows.get(bases[a]*scale%p)
                    if S:
                        allowed[k,a]=[(h,S)]
        else:
            for k,a in list(allowed):
                S=rows.get(bases[a]*scales[k]%p)
                if not S:
                    del allowed[k,a]
                else:
                    allowed[k,a].append((h,S))
                    if not compatible(allowed[k,a]):
                        del allowed[k,a]
        if not allowed:
            break
    require(allowed is not None)
    return len(allowed),used

def main():
    lines=Path(__file__).with_suffix('.tsv').read_text().splitlines()
    tested=[]
    for row in lines:
        ell,*tests=map(int,row.split())
        missing,used=check_level(ell,tests)
        require(missing==0 and used==tests,ell,missing)
        tested.append(ell)
        if '--verbose' in sys.argv:
            print(ell,len(tests),missing,flush=True)
    require(tested==[p for p in range(5,1001) if p!=13 and prime(p)])
    print('Checked levels:',len(tested),'from 5 through 1000 except 13')
    print('All residue intersections are empty.')

if __name__=='__main__':
    main()
