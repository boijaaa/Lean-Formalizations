"""Local scorer, intended only for trusted Lean input. Not a sandbox."""
import argparse,json,re,subprocess,tempfile
from pathlib import Path
root=Path(__file__).resolve().parent
tasks={p.stem:p for p in sorted((root/'tasks').glob('*.lean'))}
def evaluate(name,proof,lean):
    if not isinstance(proof,str) or not re.match(r'by\s',proof): return 'missing or invalid proof'
    if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|opaque|run_tac|elab|macro)\b|#',proof):
        return 'prohibited input'
    if any(l.strip() and not l.startswith(' ') for l in proof.splitlines()[1:]):
        return 'indent all continuation lines'
    src=tasks[name].read_text(encoding='utf-8').split(' := by\n  sorry')[0]
    decl=src.rsplit('theorem ',1)[1].split()[0]
    code=src+' := '+proof+'\n#print axioms '+decl+'\n'
    with tempfile.TemporaryDirectory() as tmp:
        p=Path(tmp)/'Trial.lean'
        p.write_text(code,encoding='utf-8')
        try:
            r=subprocess.run([lean,str(p)],capture_output=True,text=True,encoding='utf-8',timeout=90)
        except subprocess.TimeoutExpired:return 'timeout'
    log=r.stdout+r.stderr
    if r.returncode or 'sorry' in log:return 'Lean failed '+log[:350]
    line=log.strip().splitlines()[-1] if log.strip() else ''
    m=re.fullmatch(r"'(?:Panel|Selection)\."+decl+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",line)
    if not m or (m[1] and set(m[1].split(', '))-{'Classical.choice','propext','Quot.sound'}):
        return 'axiom check failed '+line
    return 'pass'
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('submission')
    p.add_argument('--lean',default='lean')
    args=p.parse_args()
    version=subprocess.check_output([args.lean,'--version'],text=True).strip()
    if not version.startswith('Lean (version 4.8.0,'):raise SystemExit('Use Lean 4.8.0')
    answers=json.loads(Path(args.submission).read_text(encoding='utf-8'))
    if not isinstance(answers,dict) or set(answers)-set(tasks):raise SystemExit('Invalid task IDs')
    result={k:evaluate(k,answers.get(k),args.lean) for k in tasks}
    score=sum(v=='pass' for v in result.values())
    print(json.dumps(dict(version=version,passed=score,total=len(tasks),results=result),indent=2,ensure_ascii=False))
    raise SystemExit(0 if score==len(tasks) else 1)
