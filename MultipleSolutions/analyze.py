"""Offline exact experiment. Python 3.10+. No inference about unrecorded preferences."""
from pathlib import Path
from itertools import combinations,product
from collections import Counter
import csv,io,json,sys
here=Path(__file__).resolve().parent
data=json.loads((here/'inputs.json').read_text(encoding='utf8'))
names=['equal','unique','pair','all']
def test(S):
    assert all(S) and len(S)>0
    overlap=set.intersection(*S)
    preds=[all(x==S[0] for x in S),len(overlap)==1,
           all(a&b for a,b in combinations(S,2)),bool(overlap)]
    return ''.join(str(int(v)) for v in preds)
def stats(c):
    return dict(patterns=dict(sorted(c.items())),cases=sum(c.values()),
       yes=[sum(n for b,n in c.items() if b[i]=='1')for i in range(4)],
       mismatch_with_all=[sum(n for b,n in c.items() if b[i]!=b[3]) for i in range(4)])
def subsets(x,lo=1):
    for k in range(lo,len(x)+1):yield from combinations(x,k)
def response():
    # Exhaust the three possible repetition patterns, up to relabelling
    # the four alternatives and reordering the three questions.
    out={}
    for pattern in ['AAA','AAB','ABC']:
        row={}
        for key, sizes in [('no_limit',(1,2,3,4)),('at_least_two',(2,3,4)),('exactly_two',(2,))]:
            options=[[set(s) for s in subsets('ABCD') if v in s and len(s) in sizes]
                     for v in pattern]
            row[key]=stats(Counter(test(ss) for ss in product(*options)))
        out[pattern]=row
    # Two completions of ABC, each allowing exactly two options per question.
    for values,expected in [(('AB','BA','CA'),'0111'),(('AB','BC','CA'),'0010')]:
        assert all(v in s for v,s in zip('ABC',values))
        assert test([set(s) for s in values])==expected
    return out

def h(x,y):return sum(a!=b for a,b in zip(x,y))
def sides(xs):return [h(xs[i],xs[j])for i,j in [(0,1),(1,2),(2,0)]]
def wins(xs,r,j):
    ys=xs.copy()
    y=ys[r]
    ys[r]=y[:j]+str(1-int(y[j]))+y[j+1:]
    a,b,c=sides(ys)
    return a==b==c and a>0
def solve(xs):
    return {(i+1,j+1)for i in range(3)for j in range(len(xs[0]))if wins(xs,i,j)}
def triples(ss):
    def count(k):
        return stats(Counter(test(t)for t in combinations(ss,k)))
    return dict(groups=len(ss),two=count(2),three=count(3))
def group_table(xs,sets):
    # Actual outcome by directly flipping ONE fixed cell and checking every scenario.
    table=[]
    for g in subsets(list(range(len(xs))),2):
        valid=[f'{r+1}.{j+1}'for r in range(3) for j in range(6) if all(wins(xs[k],r,j) for k in g)]
        labels=test([sets[k] for k in g])
        assert bool(valid)==bool(int(labels[3]))
        table.append([''.join(str(i+1)for i in g),' '.join(valid),*map(int,labels),int(bool(valid))])
    return table
def bit():
    old=data['triangle']
    src=old['five']
    assert [list(s)for s in sorted(solve(src))]==old['success']
    assert sides(src)==[2,1,3]
    out={};table=None
    for b in '01':
        xs=[[x[:i]+b+x[i:] for x in src]for i in range(6)]
        assert all(sides(x)==[2,1,3] for x in xs)
        sets=[solve(x) for x in xs]
        assert all(s=={(3,2+(i<2)),(3,5+(i<5))} for i,s in enumerate(sets))
        rows=group_table(xs,sets)
        if table is None:table=rows
        else:assert table==rows
        valid=[tuple(r[2:6]) for r in rows]
        minimum=minpanel(valid)
        assert minimum is None and all(v[2]==v[3] for v in valid)
        def rel(x):
            # Choose first/last column with ABC = 011. These positions can be read only in the visible-input control.
            pos=[j for j in range(6)if ''.join(t[j] for t in x)=='011']
            assert len(pos)==2
            return [wins(x,2,j) for j in (pos[0],pos[-1])]
        out[b]=dict(cases=xs,distinct_inputs=len(set(map(tuple,xs))),solutions=[sorted(s) for s in sets],
             scores=stats(Counter(''.join(map(str,v))for v in valid)),minimum_fixed=minimum,
             visible_success=[sum(k) for k in zip(*(rel(x)for x in xs))])
    return out,table
def minpanel(signatures):
    def diff(sub):return len(set(zip(*sub)))==4
    return next((n for n in range(1,5) if any(diff(x)for x in combinations(sorted(set(signatures)),n))),None)
def perm(src):
    from itertools import permutations
    xs=[list(t)for t in sorted(set(tuple(''.join(s[i] for i in p) for s in src)for p in permutations(range(5))))]
    assert len(xs)==30 and xs[6]==src
    sets=[solve(x)for x in xs]
    assert all(sides(x)==[2,1,3] for x in xs) and all(len(s)==2 for s in sets)
    for x,s in zip(xs,sets):
        assert s=={(3,i+1)for i in range(5)if x[0][i]!=x[1][i]}
    results=triples(sets)
    raw=[]
    for n in (2,3):
        for g in combinations(range(30),n):
            labels=test([sets[k]for k in g])
            # Do not reuse the set intersection to score. Try all 15 actual interventions again.
            success=[f'{r+1}.{j+1}' for r in range(3)for j in range(5)if all(wins(xs[k],r,j) for k in g)]
            assert bool(int(labels[-1]))==bool(success)
            raw.append([' '.join(str(i+1)for i in g),' '.join(success),*map(int,labels),int(bool(success))])
    fixed=[[7,23],[7,13],[7,13,1]]
    panel=[test([sets[i-1]for i in case])for case in fixed]
    results.update(fixed=fixed,patterns=panel,minimum=minpanel([tuple(r[2:6])for r in raw]))
    assert panel==['1011','0111','0010'] and results['minimum']==3
    # A separate control sees the columns and uses relative positions.
    def visible(x):
        pos=[j for j in range(5) if x[0][j]!=x[1][j]]
        return len(pos)==2 and all(wins(x,2,j) for j in pos)
    results['relative']=sum(visible(x) for x in xs)
    return results,raw,[[i,*x,' '.join(str(t[1])for t in sorted(s))]for i,(x,s)in enumerate(zip(xs,sets),1)]

def ci():
    d=data['ci']
    # Last decision only, using all histories with >=2 valid final moves. All worlds with A=0
    # represent one element from each pair of complementary binary assignments.
    def valid(t):
        edges=[m[i]for m,i in zip(d['menus'],t)]
        return sum(all(w[i]^w[j]==b for i,j,b in edges) for tail in product(range(2),repeat=5) for w in [(0,)+tail])==1
    by={p:{k+1 for k in range(4)if valid(p+(k,))}for p in product(range(4),repeat=4)}
    assert sum(map(len,by.values()))==d['success']==264
    assert len(by)*4==d['total']==1024
    sets=[s for s in by.values() if len(s)>=2]
    return dict(by_solution_count=dict(sorted(Counter(map(len,by.values())).items())),
                multi=triples(sets))
def bridge():
    s=data['bridge']
    # mask 63 is full inclusion. The single deletions have one bit missing.
    removed=[{i for i in range(6) if (63^(1<<i)) in masks} for masks in s.values()]
    return dict(conditions=list(s),success=[len(z)for z in removed],common=len(set.intersection(*removed)),
                code=test(removed),all_masks=[len(v)for v in s.values()],common_masks=len(set.intersection(*(set(v)for v in s.values()))))
if __name__=='__main__':
    if not __debug__:raise SystemExit('Do not use -O.')
    bit_test,rows=bit()
    perm_test,cases,layouts=perm(data['triangle']['five'])
    out={'permutation':perm_test,'order':names,'choice':response(),'insertion':bit_test,'ci':ci(),'bridge':bridge()}
    st=io.StringIO()
    w=csv.writer(st,lineterminator='\n')
    w.writerows([['insertion_cases','common_cells',*names,'direct_test']]+rows)
    def tab(header,xs):
        f=io.StringIO()
        csv.writer(f,lineterminator='\n').writerows([header]+xs)
        return f.getvalue()
    for f,content in [('insertion.csv',st.getvalue()),('groups.csv',tab(['layout_ids','common_cells',*names,'direct_test'],cases)),('layouts.csv',tab(['id','A','B','C','valid_C_columns'],layouts)),('summary.json',json.dumps(out,indent=2)+'\n')]:
        if '--write' in sys.argv:(here/f).write_bytes(content.encode())
        assert (here/f).read_text(encoding='utf8')==content
    print('All checks passed.')
    for key in ('two','three'):
        a=perm_test[key]
        print(key, a['cases'], 'groups, mismatches:', *a['mismatch_with_all'])
    print('Minimum fixed yes/no questions:', perm_test['minimum'])
