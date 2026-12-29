"""Independent finite check. Python >=3.10. No network, no packages."""
from itertools import combinations, product
from collections import defaultdict

P = list(combinations(range(4),2))
Q = list(combinations(range(5),2))

def gate(x, pins, is_or):
    a,b = (x[i] for i in pins)
    return (a | b) if is_or else (a & b)

def circuit(j,x,k):
    a = gate(x,P[j//80],j&4) ^ (k==1)
    b = gate((*x,a),Q[j//8%10],j&2) ^ (k==2)
    return (a | b) if j&1 else (a & b)

def make_row(j):
    y,f,g = zip(*((circuit(j,x,0),circuit(j,x,1),circuit(j,x,2))
                   for x in product((0,1),repeat=4)))
    m = tuple(a^b for a,b in zip(y,f))
    n = tuple(a^b for a,b in zip(y,g))
    return y + tuple(a|b for a,b in zip(m,n)) + m + n

R = [make_row(j) for j in range(480)]
groups = defaultdict(list)
for j,r in enumerate(R):
    groups[r[:32]].append(j)

def common(rows):
    # Every candidate in rows has the same feasibility bit at each input.
    return all(not R[rows[0]][16+k] or any(all(R[i][32+k+offset] for i in rows)
               for offset in (0,16)) for k in range(16))

def check():
    assert len(groups)==264 and len(set(R))==408
    assert R[2][:32]==R[4][:32] and R[2][36:53:16]==(1,0) and R[4][36:53:16]==(0,1)
    assert R[25]==R[49]
    five=(3,5,6,9,10)
    bits=set()
    required=0
    feasible=0
    adaptive=0
    fixed=0
    for base,ids in groups.items():
        if not common(ids):
            required+=len(ids)
            q=next(p for p in five if len({R[i][32+p] for i in ids})>1)
        else:
            q=None
        for i in ids:
            after=[j for j in ids if q is None or R[i][32+q]==R[j][32+q]]
            batch=[j for j in ids if all(R[i][32+p]==R[j][32+p] for p in five)]
            for k in range(16):
                if base[16+k]:
                    feasible+=1
                    adaptive+=R[i][32+k if all(R[j][32+k] for j in after) else 48+k]
                    fixed+=R[i][32+k if all(R[j][32+k] for j in batch) else 48+k]
        for i,j in combinations(ids,2):
            if common([i,j]):
                continue
            # One bit per permitted extra question. At least one must distinguish i from j.
            bits.add(sum(1<<p for p in range(32) if R[i][32+p]!=R[j][32+p]))
    assert (required,feasible,adaptive,fixed)==(264,5760,5760,5760)
    print('480 circuits, 264 records, 408 complete effect profiles.')
    print('Adaptive (0 / 1 extra):',480-required,required)
    print('Successful feasible interventions, adaptive and fixed:',adaptive,fixed)
    # No pairwise conflict is sufficient here: only two possible actions,
    # and the feasibility flag is shared. With >2 actions this could fail.
    for n in range(6):
        passed=total=0
        for qs in combinations(range(32),n):
            total+=1
            mask=sum(1<<q for q in qs)
            if all(mask & b for b in bits):
                passed+=1
        print('Fixed, size %d: %d of %d question sets suffice.'%(n,passed,total))
        assert (passed==0 if n<5 else passed==192)
    print('OK')

if __name__=='__main__':
    check()
