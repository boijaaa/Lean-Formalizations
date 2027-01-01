"""Create the public problems and the separate reference submission."""
import json,re
from pathlib import Path
root=Path(__file__).resolve().parent
ref=root/'reference'
a=(ref/'Selection.lean').read_text()
b=(ref/'Panel.lean').read_text()
answers={}
def add(key,ctx,goal,proof):
    assert proof.startswith('by')
    (root/'tasks'/f'{key}.lean').write_text(ctx.rstrip()+'\n\n'+goal.strip()+' := by\n  sorry\n',encoding='utf-8')
    answers[key]=proof.strip()
def get(s,name):
    start=s.index('theorem '+name+' ')
    h,proof=s[start:].split(' := by',1)
    return h, 'by'+re.split(r'\n(?=\S)',proof)[0]
for i,name in enumerate(['safe_iff_hits','unavoidable','deletion','after_check','sufficient_search_iff'],1):
    ctx=a.split('theorem safe_iff_hits')[0]
    if i==5:ctx=ctx+'\nend Selection\nnamespace Selection\n'
    add('A'+str(i),ctx,*get(a,name))
ctx=b.split('def legal223Mask')[0]
for i,name in enumerate(['binary','legal','legal223','constrained','pairs223'],1):
    mask=b.split('def '+name+'Mask : Table := ')[1].splitlines()[0]
    upper=get(b,name+'_upper')[1][3:].replace(name+'Mask','chosen')
    lower=get(b,name+'_lower')[1][3:]
    proof=f'''by
  let chosen : Table := {mask}
  have upper : safe {name} chosen := by
'''+''.join('  '+l+'\n' for l in upper.splitlines())+f'''  refine ⟨chosen, upper, ?_⟩
  intro m hs
  change {mask.count('1')} ≤ cost m
'''+lower
    goal=f'theorem optimum : ∃ chosen, safe {name} chosen ∧ ∀ m, safe {name} m → cost chosen ≤ cost m'
    add('B'+str(i),ctx,goal,proof)
ctx+='\n'+next(l for l in b.splitlines() if l.startswith('def five :'))+'\n'
add('C1',ctx,'theorem counterexample : ∃ t, legal223 t ∧ agrees five t ∧ ¬ separates t',
    'by\n  refine ⟨'+b.split('def trap : Table := ')[1].splitlines()[0]+', ?_⟩\n  simp [legal223,legal,binary,agrees,five,target,separates]')
add('C2',ctx,*get(b,'invisible'))
(ref/'answers.json').write_text(json.dumps(answers,ensure_ascii=False,indent=2)+'\n', encoding='utf-8')
