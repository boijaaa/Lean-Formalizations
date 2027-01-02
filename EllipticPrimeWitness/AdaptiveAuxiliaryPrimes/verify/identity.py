from split import G,H,need
from flint import fmpz_poly as P
x=P([0,1])
a3=3*x**4+12*x
a4=2*(x**6+20*x**3-8)
z=(4*(x**3+1))**2
a5=z*a4-a3**3
a6=a3*(a5-a4**2)
a7=a5*a3**3-z*a4**3
a8=a4*(a6*a3**2-a5**2)
f=z*a8*a6**3-a5*a7**3
g=P(G)
h=P(H)
need(f==(g*h)(x**3))
print('division polynomial identity OK')
d=int(g.resultant(h))
for i in (2,3,13):
    e=0
    while d%i==0:d//=i;e+=1
    print(i,e)
need(abs(d)==1)
