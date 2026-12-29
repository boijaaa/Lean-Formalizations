"""Reproduce the public mathematical checks with no external inputs."""
from itertools import product,combinations
import csv, json, sys
from pathlib import Path
from collections import defaultdict,Counter
from functools import cache
BASE=Path(__file__).resolve().parent
names=('identify','each','same','unique','pairs','shared')
# A tuple of nonempty bit masks represents possible answers, one mask per state.
@cache
def conditions(m):
    assert all(a>0 for a in m) and m
    common=m[0]
    for x in m[1:]: common &= x
    return (len(m)==1,all(m),len(set(m))==1,common.bit_count()==1,
            all(a&b for a,b in combinations(set(m),2)),bool(common))
def compatible_rules():
    # Two abstract constraints. No labels are estimated by this script.
    cases = {'agree': ((1, 1), True), 'conflict': ((1, 2), False)}
    results = {}
    for label, active in [('neither', ()), ('agree_only', ('agree',)),
                          ('conflict_only', ('conflict',)), ('both', tuple(cases))]:
        checks = [cases[k] for k in active]
        results[label] = [n for i, n in enumerate(names)
                          if all(conditions(m)[i] == v for m, v in checks)]
    assert [len(v) for v in results.values()] == [6, 5, 5, 4]
    assert results['both'] == list(names[2:])
    return results

# Test instances adapted from the definitions in the specified FiveLaws commit.
P=list(combinations(range(4),2))
Q=list(combinations(range(5),2))
def sim(c,x,k=0):
    def join(xx,ij,op):
        l,r=(xx[i] for i in ij)
        return (l|r) if op else (l&r)
    xx=[(x>>i)&1 for i in (3,2,1,0)]
    z=join(xx,P[c//80],c&4)^(k==1)
    y=join(xx+[z],Q[(c//8)%10],c&2)^(k==2)
    return (z|y) if c&1 else (z&y)
def record(c):
    t=tuple(sim(c,x) for x in range(16))
    g=tuple(sim(c,x,1)!=t[x] for x in range(16))
    h=tuple(sim(c,x,2)!=t[x] for x in range(16))
    return t+tuple(int(a or b) for a,b in zip(g,h))+g+h
R=[record(c) for c in range(480)]
def tasks():
    # Observations and unique targets. No theorem answers assigned manually.
    for p in range(1,9):
        for stop in (True,False):
            cases=[]
            for low,eligible in product(range(2),repeat=2):
                outcome=2 if low>=p else (1 if not low or eligible else 0)
                cases.append((low,(outcome==2) if stop else outcome))
            yield 'SIE','stop' if stop else 'decision',p,cases
    for x in range(16):
        yield 'NL-SIE','feasible',x,[(r[:16],r[16+x]) for r in R]
        yield 'NL-SIE','gate1',x,[(r[:32],r[32+x]) for r in R]
    old=[3,7,11,19,12,16,17,0,18,1,20,2,4,21,5,22]
    for q in range(32):
        yield 'Aion-Kairos','one-more',q,[(tuple(R[c][i] for i in old+[q]),c) for c in (1,25)]
    def value(f,x):
        return f if f<2 else ((x>>((f-2)//2))&1)^(f%2)
    keys=[0,85,102,120,128]
    for n in range(1,6):
        yield 'Shanti','identify',n,[(tuple(value(f,x) for x in keys[:n]),f) for f in range(18)]
    for x in range(256):
        yield 'Shanti','next-bit',x,[(value(f,0),value(f,x)) for f in range(18)]
    old=[44,119,78,241,108,85,231,109,70,174,59,95,47,197,32,101,
         243,184,43,68,116,51,201,165,228,66,87,171,73,127,179,100]
    def out(f,x):
        a,b=x>>5&1,x>>6&1
        return (a^b) if f==0 else 1-(a&b)
    for x in range(256):
        yield 'Epistemic','one-more',x,[(tuple(out(f,j) for j in old+[x]),f) for f in (0,1)]
def transfer():
    rows=[]
    for name,kind,q,cases in tasks():
        # Direct test: build decoder until a conflicting label is encountered.
        decoder={}
        good=True
        groups=defaultdict(list)
        for obs,y in cases:
            if decoder.setdefault(obs,y)!=y: good=False
            groups[obs].append(1<<y)
        preds=tuple(all(v) for v in zip(*(conditions(tuple(d)) for d in groups.values())))
        assert preds[2:]==(good,)*4
        rows.append([name,kind,q,int(good),*map(int,preds)])
    results={}
    for a,b in dict.fromkeys(tuple(x[:2]) for x in rows):
        sub=[x for x in rows if x[:2]==[a,b]]
        results[a+'/'+b]=dict(n=len(sub),positive=sum(x[3] for x in sub),
             hits=[sum(x[3]==x[i] for x in sub) for i in range(4,10)])
    assert [r[2] for r in rows if r[0]=='Aion-Kairos' and r[3]]==[28,29,30,31]
    assert sum(r[3] for r in rows if r[0]=='Epistemic')==64
    return results,rows
def moves(t,x,v):
    # An already achieved target imposes no restriction. Bit 4 is "no move".
    if t[x]==v: return 31
    return sum(1<<j for j in range(4) if t[x^(1<<j)]==v) or 16
def separate():
    # New scenario: conceal which of two/three distinct tables is in force,
    # for the SAME x and desired value. These are NOT original experiment trials.
    tables={}
    for c,r in enumerate(R): tables.setdefault(r[:16],c)
    assert len(tables)==68
    res={}
    for n in [2,3]:
        dist=Counter()
        sample={}
        for x,t in product(range(16),range(2)):
            by=defaultdict(list)
            for table,c in tables.items(): by[moves(table,x,t)].append(c)
            for m in combinations(sorted(by),n):
                pred=conditions(m)
                # Independent brute check: actually try the five possible moves.
                truth=any(all(mask & (1<<j) for mask in m) for j in range(5))
                assert pred[-1]==truth
                # Only expose nontrivial sets and actual flips for the examples.
                if all(mk<16 for mk in m):
                    key='overlap' if truth and not pred[3] else ('triangle' if not truth and pred[4] else None)
                    if key and key not in sample:
                        sample[key]=dict(x=x,goal=t,circuits=[by[mk][0] for mk in m],
                           allowed=[[j for j in range(5) if mk&(1<<j)] for mk in m])
            # Count actual table groups with multiplicities, including identical answer sets.
            from itertools import combinations_with_replacement
            from math import comb,prod
            for m in combinations_with_replacement(sorted(by),n):
                wt=prod(comb(len(by[b]),cnt) for b,cnt in Counter(m).items())
                if not wt: continue
                pred=conditions(m)
                truth=any(all(mask & (1<<j) for mask in m) for j in range(5))
                assert pred[-1]==truth
                dist[(truth,pred)]+=wt
        assert sum(dist.values())==32*comb(68,n)
        res[str(n)]=dict(n=sum(dist.values()),positive=sum(w for (y,p),w in dist.items() if y),
                       fp=[sum(w for (y,p),w in dist.items() if p[i] and not y) for i in range(6)],
                       fn=[sum(w for (y,p),w in dist.items() if not p[i] and y) for i in range(6)],examples=sample)
    return res
def truth_table():
    from itertools import combinations_with_replacement
    return [[','.join(str(mask) for mask in t),*map(int,conditions(t))]
        for n in (1,2,3) for t in combinations_with_replacement(range(1,8),n)]
if __name__=='__main__':
    if not __debug__: raise SystemExit('Do not use -O')
    import io
    constraints=compatible_rules()
    r,rows=transfer()
    checked=separate()
    assert len(rows)==597 and len(truth_table())==119
    out=dict(order=names, constraints=constraints, single=r, multi=checked)
    def table(headers,items):
        st=io.StringIO()
        w=csv.writer(st,lineterminator='\n')
        w.writerow(headers)
        w.writerows(items)
        return st.getvalue()
    files={'results.json':json.dumps(out,ensure_ascii=False,indent=2)+'\n',
        'tests.csv':table(['study','task','query','decodable',*names],rows),
        'patterns.csv':table(['nonempty_masks',*names],truth_table())}
    for name,s in files.items():
        if '--write' in sys.argv: (BASE/name).write_bytes(s.encode())
        else: assert (BASE/name).read_text(encoding='utf8')==s,name
    print('Compatible rule counts:', [len(v) for v in constraints.values()])
    print('Single-answer conditions:', len(rows), 'positive:', sum(r[3] for r in rows))
    print('Agreement with direct decoding:', [sum(r[i]==r[3] for r in rows) for i in range(4,10)])
    for n, row in checked.items():
        print(n, 'tables:', row['positive'], 'of', row['n'], 'have a common action.')
        print('False positives:',row['fp'],'False negatives:',row['fn'])
    print('Checks passed.')
