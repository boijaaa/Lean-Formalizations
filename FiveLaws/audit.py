"""Independent enumeration and regeneration of the Lean certificate. Python 3.10+, no dependencies."""
from itertools import product, combinations
from pathlib import Path
from random import Random
from collections import defaultdict
import sys

P,Q = [list(combinations(range(n),2)) for n in (4,5)]
def output(c,x,k):
    def gate(val, pair, op):
        l,r = [val[i] for i in pair]
        return l|r if op else l&r
    z = gate(x, P[c//80], c&4) ^ (k==1)
    y = gate(x+(z,), Q[c//8%10], c&2) ^ (k==2)
    return (z|y) if c&1 else (z&y)

def row(c):
    out = [[output(c,x,k) for k in range(3)] for x in product((0,1),repeat=4)]
    y,l,r=zip(*out)
    a=tuple(u^v for u,v in zip(y,l))
    b=tuple(u^v for u,v in zip(y,r))
    return y+tuple(u|v for u,v in zip(a,b))+a+b

R=[row(c) for c in range(480)]
def bits(xs):
    return sum(x<<i for i,x in enumerate(xs))
def allow(t,x,v):
    if t[x]==v:
        return set(range(5))
    return {j for j in range(4) if t[x^(1<<j)]==v} or {4}
def array(name,values):
    parts=[','.join(str(n) for n in values[i:i+14]) for i in range(0,len(values),14)]
    return f'def {name} : Array Nat := #[\n  '+',\n  '.join(parts)+']\n'
def make():
    out=['import Std\n\n/-! 自動生成した候補符号と証人。各値の正しさは Capacity.lean が独立に検査する。 -/\nnamespace Cert\n']
    for name,cols,n in [('plain',[0],68),('possible',[1],109),('paired',[0,1],264),('both',[0,2,3],408)]:
        ids={}
        for c,r in enumerate(R):
            key=bits(tuple(y for b in cols for y in r[16*b:16*(b+1)]))
            ids.setdefault(key,c)
        assert len(ids)==n
        print(name,n)
        out.extend([array(name+'Codes',list(ids)),array(name+'Examples',list(ids.values()))])
    ids={}
    for c,r in enumerate(R):
        ids.setdefault(r[:16],c)
    moves={c:[allow(t,x,v) for x,v in product(range(16),range(2))] for t,c in ids.items()}
    def compatible(i,j):
        return all(a&b for a,b in zip(moves[i],moves[j]))
    edges=[(i,j) for i,j in combinations(moves,2) if compatible(i,j)]
    active=set().union(*edges)
    matching=next(g for g in combinations(edges,3) if set().union(*g)==active)
    singles=[(i,) for i in moves if i not in active]
    groups=singles+list(matching)
    assert len(groups)==65
    key={i:g for g,group in enumerate(groups) for i in group}
    enc=[key[ids[r[:16]]] for r in R]
    plans=[]
    for group in groups:
        p=[min(set.intersection(*vals)) for vals in zip(*(moves[i] for i in group))]
        plans.append(sum(a<<(3*j) for j,a in enumerate(p)))
    triple=next(g for g in combinations(sorted(active),3) if all(not compatible(*e) for e in combinations(g,2)))
    witness=[i[0] for i in singles]+list(triple)
    assert len(witness)==65
    def miss(i,j):
        return next((k for k,(a,b) in enumerate(zip(moves[i],moves[j])) if a.isdisjoint(b)),0)
    qs=[sum(miss(i,j)<<(5*k) for k,j in enumerate(witness)) for i in witness]
    for c,r in enumerate(R):
        for x,t in product(range(16),range(2)):
            assert (plans[enc[c]]>>(3*(2*x+t)))&7 in allow(r,x,t)
    for i,j in combinations(witness,2):
        assert not compatible(i,j)
    print('external actions',len(groups),'matched pairs',matching,'independent triple',triple)
    for name,vals in [('encode65',enc),('plans',plans),('incompatible',witness),('questions',qs)]:
        out.append(array(name,vals))
    return '\n'.join(out)+'\nend Cert\n'

def followup():
    old=[3,7,11,19,12,16,17,0,18,1,20,2,4,21,5,22]
    assert all(R[1][k]==R[25][k] for k in old)
    assert [k for k in range(32) if R[1][k]!=R[25][k]]==[28,29,30,31]
    assert R[2][4]==0 and R[2][12]==1
    assert output(2,(0,1,0,0),1)==1 and output(2,(1,1,0,0),1)==0
    assert R[2][:32]==R[4][:32]
    rng=Random(192)
    assert rng.sample(range(8),3)[:2]==[5,6]
    rows=rng.sample(range(256),256)
    assert rows[:32]==[44,119,78,241,108,85,231,109,70,174,59,95,47,197,32,101,
                       243,184,43,68,116,51,201,165,228,66,87,171,73,127,179,100]
    assert all(k & 96 for k in rows[:32])
    assert (131 & 96)==0 and 131 in rows[32:128]
    keys=[0x00,0x55,0x66,0x78,0x80]
    col=lambda f,t: f if f<2 else ((t>>((f-2)//2))&1)^(f&1)
    assert len({tuple(col(f,t) for t in keys) for f in range(18)})==18
    line=[0,0,0,1,0,1,1,1,0,0,0,0,0]
    assert len({4*line[i-1]+2*line[i]+line[(i+1)%13] for i in range(13)})==8
    for p in range(1,9):
        # All distinct starting streaks can be distinguished using low rounds.
        assert len({tuple(k+n>=p for n in range(1,p+1)) for k in range(p)})==p
    print('SIE, Aion-Kairos, Yada-Relay, Epistemic and transport witnesses OK')

if __name__=='__main__':
    if not __debug__: raise SystemExit('Run without -O.')
    dst=Path(__file__).with_name('Cert.lean')
    cert=make()
    if sys.argv[1:]==['--generate']:
        dst.write_text(cert,encoding='utf8')
    assert dst.read_text(encoding='utf8')==cert
    followup()
