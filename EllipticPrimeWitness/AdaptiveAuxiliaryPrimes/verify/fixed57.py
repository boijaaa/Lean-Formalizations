from math import gcd, isqrt, prod
R = 2575385701460656438537
groups = [
 [7,19,223],
 [R,43,139,163,181,499,701,1039,1129,1951,5953,10273,13963,398581,716899,1379821,1426151,8678203,21382423],
 [1013,1987,8017,8209,8971,14143,14251,26053,149057,184081,316681,342187,990259,1372957,4510819,5944069,6185989,9258439],
 [8929,1030219,1291063,2402089,6516511,10622587,11075131],
 [1373041,2399911,2402203,3545317,3770051,4110493,19984051],
 [4456213,17815549],
 [28960853]]
large = {
 R:(11,[2,3,7,13,775283305234849]),
 775283305234849:(7,[2,3,8075867762863]),
 8075867762863:(6,[2,3,448659320159]),
 448659320159:(7,[2,7,33199,965303])}
def certify(p):
    if p not in large:
        assert 2 <= p <= 3*10**7
        assert all(p%i for i in range(2,isqrt(p)+1))
        return
    g,factors = large[p]
    n = p-1
    assert pow(g,n,p) == 1
    for r in factors:
        certify(r)
        assert n%r == 0 and gcd(pow(g,(p-1)//r,p)-1,p)==1
        while n%r == 0: n //= r
    assert n == 1
def verify(p,k):
    q,d = p**2,474553
    assert gcd(p,6*13*d)==1
    Q = 78*d%q,d**2%q
    def add(A,B):
        x,y=A
        a,b=B
        if A==B: u,v=3*x**2,2*y
        else:
            assert (a-x)%p
            u,v=b-y,a-x
        s=u*pow(v,-1,q)%q
        z=(s*s-x-a)%q
        return z,(s*(x-z)-y)%q
    for i in range(k):
        U=add(Q,Q)
        V=add(U,Q)
        W=add(V,V)
        L=add(W,W)
        if (Q[0]-L[0])%p==0:
            assert (Q[0]-L[0])%q and (Q[1]-L[1])%p and i+1==k
            return 1
        Q=add(L,Q)
    X,Y=Q
    x=X*pow(d,-1,q)%q
    for order,v in [(2,Y),(3,x),(6,x**3-8)]:
        if v%p==0:
            assert v%q
            return order
    raise ArithmeticError()
P = [p for row in groups for p in row]
assert len(set(P)) == len(P) == 57
for k,row in enumerate(groups):
    for p in row: certify(p)
    print(k,[p for p in row if verify(p,k)==1])
M = prod(P)
assert M**3>13**811 and M//7>10**300 and 7**6<13**5
print('57 prime witnesses verified')
