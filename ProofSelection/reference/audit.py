from itertools import product,combinations
from collections import Counter
def legal(r):
 e,u,p,g=r
 return e<=g and u<=g and g<=p
def sep(x):
 return len(set(zip(*x)))==4
def fmt(x):
 return '/'.join(''.join(map(str,r)) for r in x)
T=((1,0,1,1),(0,1,1,1),(0,0,1,0))
rows=list(product(range(2),repeat=4))
def diff(x):
 return sum(1<<i for i,(a,b) in enumerate(zip(sum(T,()),sum(x,()))) if a!=b)
def names(m):
 return ' '.join(str(i//4+1)+'EUPG'[i%4] for i in range(12) if m>>i&1)
def study(label,worlds):
 worlds=list(worlds)
 assert T in worlds
 bad={diff(x):x for x in worlds if not sep(x)}
 singles=sum(k for k in bad if k.bit_count()==1)
 safe=[m for m in range(4096) if all(m&k for k in bad)]
 cores=[m for m in safe if all(m^(1<<i) not in safe for i in range(12) if m>>i&1)]
 print(label,len(worlds),len(bad),names(singles),len(safe),Counter(m.bit_count() for m in cores))
 for m in sorted(cores,key=int.bit_count)[:6]:print(names(m))
 hidden=[k for k in bad if not k&singles]
 if hidden:
  k=min(hidden,key=int.bit_count);print('hidden',fmt(bad[k]),names(k))
 return worlds,bad,cores
a=study('free',product(rows,repeat=3))
v=[r for r in rows if legal(r)]
b=study('legal',product(v,repeat=3))
def evaluate(Q):
 common=set.intersection(*Q)
 return tuple(map(int,(all(x==Q[0] for x in Q),len(common)==1,all(x&y for x,y in product(Q,repeat=2)),bool(common))))
hands=[set(x) for x in combinations(range(3),2)]
allsets=hands+[{0},{1},{2},{0,1,2}]
def feasible(sets,k):
 return sorted({evaluate(q) for q in product(sets,repeat=k)})
assert feasible(allsets,3)==v
c=study('pairs',product(feasible(hands,3),repeat=3))
d=study('pairs223',product(*(feasible(hands,n) for n in (2,2,3))))
e=study('legal223',product(*(feasible(allsets,n) for n in (2,2,3))))
for worlds,bad,cores in [a,b,c,d,e]:
 print("obstacles", [names(k) for k in bad if all(k&j!=j for j in bad if k!=j)])
