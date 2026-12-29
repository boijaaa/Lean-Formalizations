"""Clean verification. Python 3.10+, Lean 4.13.0 (Std, Lean only), no Lake packages."""
from pathlib import Path
from tempfile import TemporaryDirectory
from concurrent.futures import ThreadPoolExecutor
import os, re, sys, subprocess, shutil

root = Path(__file__).resolve().parent
individual = ['SIE','NLSIE','AionKairos','Shanti','Epistemic']
stages = [individual + ['Common','Cert'],['RelayBound','Transport','Order','Capacity'],['Compare'],['Audit']]
modules = sum(stages,[])

def invoke(args,where):
    env = os.environ.copy()
    env.update(LEAN_PATH=str(where),PYTHONUTF8='1')
    r = subprocess.run(args,cwd=where,env=env,capture_output=True,encoding='utf8')
    log = (r.stdout + r.stderr).strip()
    if r.returncode or 'warning:' in log or 'sorryAx' in log or 'error:' in log:
        raise RuntimeError(' '.join(args)+'\n'+log)
    return log

def check():
    lean = shutil.which('lean')
    if not lean:
        raise SystemExit('Lean 4.13.0 is required.')
    version = invoke([lean,'--version'],root)
    print(version)
    if 'version 4.13.0,' not in version:
        raise SystemExit('Use Lean 4.13.0 (see lean-toolchain).')
    with TemporaryDirectory(prefix='five-laws-') as tmp:
        tmp=Path(tmp)
        contents={}
        for name in modules:
            f=root/(name+'.lean')
            s=f.read_text(encoding='utf8')
            if re.search(r'\b(sorry|admit|sorryAx|axiom|unsafe)\b',s):
                raise ValueError('Unexpected declaration or proof hole in '+f.name)
            if name!='Capacity' and re.search(r'\bnative_decide\b',s):
                raise ValueError('Native check outside Capacity')
            if name in individual and re.findall(r'^import\s+(.+)$',s,re.M)!=['Std']:
                raise ValueError('Unexpected import in '+name)
            contents[name]=s
        def build(name):
            folder=tmp/name if name in individual else tmp
            folder.mkdir(exist_ok=True)
            fn=name+'.lean'
            shutil.copyfile(root/fn,folder/fn)
            log=invoke([lean,'-o',name+'.olean',fn],folder)
            if folder!=tmp:
                shutil.copyfile(folder/(name+'.olean'),tmp/(name+'.olean'))
            return name,log
        count=0
        for stage in stages:
            with ThreadPoolExecutor(max_workers=3) as pool:
                for name,log in pool.map(build,stage):
                    n=len(re.findall(r'^(?:private )?theorem ',contents[name],re.M))
                    print('PASS',name,'isolated' if name in individual else 'module','theorem commands',n,flush=True)
                    if log: print(log,flush=True)
                    count+=n
        print('Total explicit theorem commands (includes private and reused lemmas):',count)
        print(invoke([sys.executable,'-B',str(root/'audit.py')],tmp))
        print('All checks passed.')
if __name__=='__main__':
    if hasattr(sys.stdout,'reconfigure'): sys.stdout.reconfigure(encoding='utf8')
    check()
