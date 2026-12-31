"""Independent spot check for every selected auxiliary prime, not a proof by sampling."""
from functools import lru_cache
from math import gcd
from pathlib import Path
from LevelSieve import D,prime,require

def division(x,p):
    B=16*(x**3+1)**2%p
    val=0,1,1,3*x**4+12*x,2*(x**6+20*x**3-8)
    @lru_cache(None)
    def psi(n):
        if n<=4:return val[n]%p
        k=n//2
        if n%2:
            a=psi(k+2)*psi(k)**3
            b=psi(k-1)*psi(k+1)**3
            return ((a-B*b) if k%2 else (B*a-b))%p
        return psi(k)*(psi(k+2)*psi(k-1)**2-psi(k-2)*psi(k+1)**2)%p
    return psi

def direct(p,j):
    f=division(78,p)
    V=f(j)**2*(4*D if j%2==0 else 1)%p
    U=(78*V-f(j-1)*f(j+1)*(1 if j%2==0 else 4*D))%p
    if not V:
        return 13*pow(U,84,p)%p
    return division(U*pow(V,-1,p)%p,p)(13)*pow(V,84,p)%p

def test(ell,p,h,steps):
    n=6*(ell+13**2*h)+1
    require(gcd(n,6)==1)
    c=(p-1)//ell
    vals=[pow(direct(p,n*13**a),c,p) for a in range(steps)]
    require(all(vals) and any(pow(x,169,p)!=y for x,y in zip(vals,vals[1:])),ell,p,h)

def main():
    levels=[]
    for file in ('LayerSieve.out','FastLayers.out'):
        for line in Path(__file__).with_name(file).read_text().splitlines():
            if not line or not line[0].isdigit():
                continue
            ell,p,h,steps,left=map(int,line.split())
            require(left==0 and 2<=steps<=5)
            levels.append(ell)
            test(ell,p,h,steps)
    require(levels==[n for n in range(5,35702) if n!=13 and prime(n)])
    print('One direct homogeneous sequence checked per level:',len(levels))
if __name__=='__main__':
    main()
