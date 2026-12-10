#!/usr/bin/env python3
"""Fresh dependency-aware kernel build; any failed or blocked module fails CI."""
import hashlib, json, os, re, subprocess, sys, tempfile
from pathlib import Path
from collections import defaultdict
ALLOWED={'propext','Classical.choice','Quot.sound'}
AX=re.compile(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$")
version=subprocess.check_output(['lean','--version'],text=True)
if not re.search(r'4\.36\.0,.*611c117b',version): raise SystemExit('Unexpected Lean: '+version)
sources={p.stem:p for p in Path('PathUAM').glob('*.lean')}
root=Path('PathUAM.lean')
def imports(p): return set(re.findall(r'^import PathUAM\.(\w+)\s*$',p.read_text(encoding='utf-8-sig'),re.M))
assert imports(root)==set(sources), 'root/source inventory mismatch'
deps={n:imports(p) for n,p in sources.items()}
assert all(d<=sources.keys() for d in deps.values()), 'missing import'
expected=defaultdict(list)
for line in Path('audit-targets.txt').read_text(encoding='utf-8-sig').splitlines():
    if line.strip():
        n,t=line.split();expected[n].append(t)
assert set(expected)==set(sources), 'manifest inventory mismatch'
assert all(len(t)==len(set(t)) for t in expected.values()), 'duplicate module audit'
rt=re.findall(r'^#print axioms (\S+)\s*$',root.read_text(encoding='utf-8-sig'),re.M)
assert len(rt)==len(set(rt)) and {t for ts in expected.values() for t in ts}<=set(rt), 'root audit mismatch'
build=Path(tempfile.mkdtemp(prefix='fresh-',dir='.lake')).resolve()
(build/'PathUAM').mkdir();Path('audit').mkdir(exist_ok=True)
env=os.environ.copy();env['LEAN_PATH']=str(build)+os.pathsep+env.get('LEAN_PATH','')
def compile_file(n,p,output,wanted):
    raw=Path('audit')/(n+'.raw.txt');log=Path('audit')/(n+'.log')
    print('START',n,flush=True)
    with raw.open('w',encoding='utf-8') as stream:
        try:
            code=subprocess.run(['lean','-j1','-o',str(output),str(p)],env=env,stdout=stream,stderr=subprocess.STDOUT,timeout=900).returncode
        except subprocess.TimeoutExpired: code=124
    report=raw.read_text(encoding='utf-8',errors='replace');got=[];rejected=[]
    for line in report.splitlines():
        match=AX.fullmatch(line.strip())
        if match:
            name,axioms=match.groups();used=set(axioms.split(', ')) if axioms else set()
            if used<=ALLOWED:got.append(name)
            else:rejected.append((name,sorted(used-ALLOWED)))
    passed=code==0 and output.is_file() and sorted(got)==sorted(wanted) and not rejected and 'sorryAx' not in report and 'declaration uses' not in report
    summary=f'exit={code} audited={len(got)} expected={len(wanted)} passed={passed}'
    log.write_text(version+'sha256='+hashlib.sha256(p.read_bytes()).hexdigest()+'\n'+report+'\n'+summary+'\n',encoding='utf-8')
    print(n,summary,flush=True)
    if not passed:
        output.unlink(missing_ok=True);print(report[-8000:],flush=True)
    return {'status':'passed' if passed else 'failed','exit':code,'audited':len(got),'expected':len(wanted),'rejected':rejected}
status={};pending=set(sources)
while pending:
    ready=sorted(n for n in pending if deps[n]<=status.keys())
    if not ready: raise SystemExit('Cyclic imports: '+str(sorted(pending)))
    for n in ready:
        blocked=sorted(d for d in deps[n] if status[d]['status']!='passed')
        if blocked:
            status[n]={'status':'blocked','dependencies':blocked};print('BLOCKED',n,blocked,flush=True)
        else: status[n]=compile_file(n,sources[n],build/'PathUAM'/(n+'.olean'),expected[n])
        pending.remove(n)
        Path('audit/status.json').write_text(json.dumps(status,indent=2),encoding='utf-8')
if all(v['status']=='passed' for v in status.values()):
    status['aggregate']=compile_file('aggregate',root,build/'PathUAM.olean',rt)
else:status['aggregate']={'status':'blocked'}
Path('audit/status.json').write_text(json.dumps(status,indent=2),encoding='utf-8')
sys.exit(0 if all(v['status']=='passed' for v in status.values()) else 1)
