import sys,json
from grade import evaluate,root,tasks
lean=sys.argv[1] if len(sys.argv)>1 else 'lean'
answers=json.loads((root/'reference'/'answers.json').read_text(encoding='utf-8'))
assert set(tasks)==set(answers) and len(tasks)==12
for f in tasks.values():
    assert f.read_text(encoding='utf-8').count('sorry')==1
for label,name,p in [('missing','A1',None),('sorry','A1','by sorry'),('incorrect','A1','by exact True.intro'),('false witness','C1',answers['C1'].replace('⟨1,0,1,1,0,0,0,0,0,0,1,0⟩','target')),('native','B1','by native_decide'),('valid alternate','A1',answers['A1'].replace('intro h x hx hn','intro h x hx hn\n    skip'))]:
    status=evaluate(name,p,lean)
    if label=='false witness':assert p!=answers[name]
    assert (status=='pass')==(label=='valid alternate'),(label,status)
    print(label,status.splitlines()[0])
