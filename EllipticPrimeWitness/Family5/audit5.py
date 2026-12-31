"""Integrity check for the §5 extension. No Lean evaluation happens here."""
import re, sys, argparse, hashlib
from pathlib import Path
root=Path(__file__).resolve().parent
parser=argparse.ArgumentParser()
parser.add_argument('--logs',type=Path, default=root/'logs')
parser.add_argument('--core',action='store_true')
args=parser.parse_args()
def test(b,msg):
    if not b: sys.exit('FAILED: '+msg)
for line in (root/'SHA256SUMS').read_text().splitlines():
    digest,name=line.split('  ',1)
    test(hashlib.sha256((root/name).read_bytes()).hexdigest()==digest,name)
mods="Layer Balance Obstruction Chain OddPoles Filter Sets".split()
if not args.core: mods+=["LevelVolume","Family5"]
n=0
for mod in mods:
    s=(root/(mod+'.lean')).read_text()
    test(not re.search(r'\b(sorry|admit|native_decide|axiom|sorryAx|unsafe|implemented_by|ofReduceBool)\b',s),mod+' unexpected token')
    decls=re.findall(r'^#print axioms (\S+)',s,re.M)
    log=(args.logs/(mod+'.log')).read_text()
    test((args.logs/(mod+'.status')).read_text().strip()=='0',mod+' exit')
    test(not re.search(r'error[:(]|sorryAx|declaration uses .sorry.|Lean.ofReduceBool|Lean.trustCompiler',log),mod+' unexpected log')
    found=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",log)
    test(len(found)==len(decls) and len(found)>0,mod+' number of reports')
    for decl,raw in found:
        test(any(t==decl or decl.endswith('.'+t) for t in decls),decl)
        test(set(raw.replace(' ','').replace('\n','').split(',')) <= {'propext','Classical.choice','Quot.sound'},decl+' axioms')
    test(len(set(k for k,_ in found))==len(found),mod+' duplicate')
    print(mod,len(found),'OK')
    n+=len(found)
print('Total',n,'Lean dependency reports. Integrity and saved logs OK.')
