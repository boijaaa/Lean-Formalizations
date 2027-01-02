"""Exact local tests for the 13-chain. No third-party packages.
Optional argument: directory containing small.out and large.out for the original finite check."""
from math import gcd, isqrt
from functools import lru_cache
from pathlib import Path
from collections import Counter
import sys

def require(c):
    if not c:
        raise ArithmeticError("failed check")

def prime(p):
    return p > 1 and all(p % i for i in range(2, isqrt(p)+1))

def psi_evaluator(q):
    # psi_n(78) divided by 2y for even n. See Family5/CrossCheck.py.
    x=78
    B=16*(x**3+1)**2 % q
    init=(0,1,1,3*x**4+12*x,2*(x**6+20*x**3-8))
    @lru_cache(None)
    def w(n):
        if n < 5:
            return init[n]%q
        k=n//2
        if n%2:
            a=w(k+2)*w(k)**3
            b=w(k-1)*w(k+1)**3
            return (a-B*b if k%2 else B*a-b)%q
        return w(k)*(w(k+2)*w(k-1)**2-w(k-2)*w(k+1)**2)%q
    return w

def run():
    require(gcd(36041,216252)==1 and prime(6007))
    for ell in (252293,1117301,1766057,3063569,3928577):
        require(prime(ell) and ell%216252==36041)
        require(ell%36==5 and pow(6007,(ell-1)//2,ell)==ell-1)
        u=(ell+1)//6
        A=0
        while 13**(A+1)<=4*ell+1:
            A+=1
        j=ell*u*13**A
        require(gcd(j,6)==1)
        mod=ell**2
        psi=psi_evaluator(mod)
        split=0
        for i in range(20):
            n=j*13**i
            value=psi(13*n)*pow(psi(n),-1,mod)%mod
            require(pow(value,ell-1,mod)==1)
            v=psi(n)**2%mod
            x=(78*v-4*(78**3+1)*psi(n-1)*psi(n+1))%mod
            g=(256*v**12+1024*x**3*v**9+1536*x**6*v**6+52*x**9*v**3+13*x**12)%mod
            h=value*pow(g,-1,mod)%mod
            xg=pow(g,ell-1,mod)
            xh=pow(h,ell-1,mod)
            require(xg*xh%mod==1)
            if i==0:
                print(f'first split characters mod l^2 at {ell}: {xg} and {xh}')
            split+=int(xg==xh==1)
        require(split==(0 if ell==252293 else 20))
        c=2
        while not prime(c*ell+1):
            c+=2
        q=c*ell+1
        other=psi_evaluator(q)
        a,b=other(j),other(13*j)
        r=pow(b*pow(a,-1,q),c,q)
        require(r>1)
        print(f'l={ell}, u={u}, A={A}, j={j}, l^2: 20/20 pass, split: {split}/20, q={q}, c={c}, psi(j)={a}, psi(13j)={b}, F(j)^c mod q={r}')

def audit(path):
    count=Counter()
    seen=[]
    for filename in ('small.out','large.out'):
        for line in (path/filename).read_text().splitlines():
            if not line or not line[0].isdigit():
                continue
            l,q,h,k,left=map(int,line.split())
            if l==331:
                q,h=15227,7614
            seen.append(l)
            if gcd(h,6)==1:
                require(pow(13,(q-1)//l,q)!=1)
                count['coprime to six with 13 not a power']+=1
            else:
                require(h%8==0 or h%9==0)
                count['both' if h%72==0 else '8 only' if h%8==0 else '9 only']+=1
    require(seen==[l for l in range(5,35702) if l!=13 and prime(l)])
    print('Revised lookup table:',sorted(count.items()))

if __name__=='__main__':
    run()
    if len(sys.argv)>1:
        audit(Path(sys.argv[1]))
