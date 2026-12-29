import importlib.util as i,itertools as it, json, numpy as np
import sys
from pathlib import Path
if not __debug__: raise SystemExit('Do not use -O')
import hashlib
if len(sys.argv)!=2:
    raise SystemExit("Usage: python3 crosscheck.py ../FiveLaws/audit.py")
source=Path(sys.argv[1])
expected="e9dc694825f7abf6308e1b1b333bb45e4bd9930cd250505e43d61488f15c2583"
if hashlib.sha256(source.read_bytes().replace(b'\r\n',b'\n')).hexdigest()!=expected:
    raise SystemExit("Expected the audit.py version described in README.md.")
sys.dont_write_bytecode=True
s=i.spec_from_file_location('original',source)
a=i.module_from_spec(s); s.loader.exec_module(a)
pack=json.loads(Path(__file__).with_name('results.json').read_text(encoding='utf8'))
ids={}
for j,r in enumerate(a.R): ids.setdefault(r[:16],j)
for n in (2,3):
    inds=np.array(list(it.combinations(range(68),n)))
    corr=np.zeros((6,2),dtype=int)
    npos=0
    for x,v in it.product(range(16),range(2)):
        ok=np.array([[j in a.allow(t,x,v) for j in range(5)] for t in ids],dtype=bool)[inds]
        count=ok.all(1).sum(1)
        yes=(count>0)
        npos+=yes.sum()
        same=(ok==ok[:,0:1,:]).all((1,2))
        pairs=np.logical_and.reduce([(ok[:,k,:]&ok[:,l,:]).any(1)for k,l in it.combinations(range(n),2)])
        for k,p in enumerate((np.zeros_like(yes),np.ones_like(yes),same,count==1,pairs,yes)):
            corr[k,0]+=(p&~yes).sum()
            corr[k,1]+=(~p&yes).sum()
    rec=pack['multi'][str(n)]
    assert rec['fp']==list(corr[:,0]) and rec['fn']==list(corr[:,1]) and rec['positive']==npos
    for example in rec['examples'].values():
        assert [sorted(a.allow(a.R[c][:16],example['x'],example['goal'])) for c in example['circuits']]==example['allowed']
    print(n,npos,corr.tolist())
