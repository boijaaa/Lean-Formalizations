from itertools import combinations
from pathlib import Path
from contextlib import redirect_stdout
import io
with redirect_stdout(io.StringIO()):
    from audit import a,b,c,d,e,T,names
bits=[str(i)+r for i in [1,2,3] for r in "EUPG"]
def v(x):return ' '.join(map(str,sum(x,())))
def cols(z):
 return ' ∧\n    '.join('('+' ∨ '.join(f'{z[i+j]} ≠ {z[k+j]}' for j in (0,4,8))+')' for i,k in combinations(range(4),2))
s=['import Lean','namespace Panel','structure Table where']+['  x'+i+' : Nat' for i in bits]
z=['t.x'+i for i in bits]
s+=['def target : Table := ⟨'+v(T).replace(' ',', ')+'⟩','def binary (t : Table) := '+' ∧ '.join(x+' ≤ 1' for x in z),'def legal (t : Table) := binary t ∧ '+' ∧ '.join(f'{z[i+j]} ≤ {z[k+j]}' for j in (0,4,8) for i,k in [(0,3),(1,3),(3,2)]),'def constrained (t : Table) := legal t ∧ '+' ∧ '.join(f'{z[j+2]} = 1 ∧ {z[j]} + {z[j+1]} = {z[j+3]}' for j in (0,4,8)),'def separates (t : Table) :=\n    '+cols(z),'def cost (m : Table) := '+' + '.join(x.replace('t.','m.') for x in z),'def agrees (m t : Table) :=\n    '+' ∧\n    '.join(f'({x.replace("t.","m.")} > 0 → {x} = {x.replace("t.","target.")})' for x in z),'def safe (ok : Table → Prop) (m : Table) := ∀ t, ok t → agrees m t → separates t']
s+=['def legal223 (t : Table) := legal t ∧ t.x1P = t.x1G ∧ t.x2P = t.x2G','def pairs223 (t : Table) := constrained t ∧ t.x1P = t.x1G ∧ t.x2P = t.x2G']
for label,(worlds,bad,cores),n,groups in [
 ('legal223',e,6,['1U','2E','3P','3G','1E 1P 1G','2U 2P 2G']),
 ('pairs223',d,3,['1E 1U','2E 2U','3E 3G']),
 ('binary',a,9,['1U','1G','2E','2G','3P','3G','1E 2U','1P 3U','2P 3E']),
 ('legal',b,6,['1U','2E','3P','3G','1E 1G','2U 2G']),
 ('constrained',c,3,['1E 1U','2E 2U','3E 3G'])]:
 m=min(cores,key=int.bit_count)
 assert m.bit_count()==n
 mask='⟨'+', '.join(str(m>>j&1) for j in range(12))+'⟩'
 s += [f'def {label}Mask : Table := {mask}',f'theorem {label}_upper : safe {label} {label}Mask := by','  intro t ht he','  simp only [pairs223, legal223, constrained, legal, binary] at ht','  simp [agrees, '+label+'Mask, target] at he','  unfold separates','  repeat\' apply And.intro','  all_goals omega',f'theorem {label}_lower (m : Table) (hs : safe {label} m) : {n} ≤ cost m := by']
 for k,g in enumerate(groups):
    x=next(x for i,x in bad.items() if names(i)==g)
    tab='⟨'+v(x).replace(' ',', ')+'⟩'
    terms=' + '.join('m.x'+i for i in g.split())
    s+=[f'  have need{k} : 1 ≤ {terms} := by',f'    have h := hs {tab} (by unfold {label}; simp [pairs223, legal223, constrained, legal, binary])', '    simp [agrees, target, separates] at h','    omega']
 s+=['  unfold cost','  omega',f'theorem {label}_minimum : (∀ m, safe {label} m → {n} ≤ cost m) ∧ ∃ m, safe {label} m ∧ cost m = {n} :=','  ⟨'+label+'_lower, '+label+'Mask, '+label+'_upper, rfl⟩','#print axioms '+label+'_minimum']
s+=[r"""
-- All counterexamples surviving these five checks must flip three entries.
def five : Table := ⟨1,1,0,0,1,0,0,0,0,0,1,1⟩
theorem invisible (t : Table) (ht : legal223 t) (ha : agrees five t)
    (hn : ¬ separates t) : t.x2U = 0 ∧ t.x2P = 0 ∧ t.x2G = 0 := by
  simp only [legal223, legal, binary] at ht
  simp [agrees,five,target] at ha
  unfold separates at hn
  omega
def trap : Table := ⟨1,0,1,1,0,0,0,0,0,0,1,0⟩
theorem witness : legal223 trap ∧ agrees five trap ∧ ¬ separates trap := by
  simp [legal223,legal,binary,trap,agrees,five,target,separates]
#print axioms invisible
#print axioms witness
end Panel"""]
Path('Panel.lean').write_text('\n'.join(s)+'\n')
