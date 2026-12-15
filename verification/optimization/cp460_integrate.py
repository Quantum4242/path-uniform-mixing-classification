"""CP460: isolated incremental integration, not a clean-build certificate.
Only reuse strictly restored, unchanged original modules outside the reverse
dependency closure of all replaced coefficients. New namespaced modules must
actually compile. Never overwrite or restart the original production state.
"""
import collections, hashlib, importlib.util, json, os, re, shutil, subprocess, sys, time
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
old, opt, evidence=map(lambda s:Path(s).resolve(),sys.argv[1:4])
preflight='--preflight' in sys.argv[4:]
assert sys.argv[4:] in ([],['--preflight'])
state=json.loads((old/'fresh-certification/state.json').read_text())
sources={p.stem:p for p in (opt/'PathUAM').glob('*.lean')}
orig={p.stem:p for p in (old/'PathUAM').glob('*.lean')}
assert len(sources)==1235 and len(orig)==1209
finger=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
imports=lambda p:set(re.findall(r'^import PathUAM\.(\w+)\s*$',p.read_text(encoding='utf-8-sig'),re.M))
deps={n:imports(p) for n,p in sources.items()}
assert all(d<=sources.keys() for d in deps.values())
changed={n for n,p in orig.items() if finger(p)!=finger(sources[n])}
shared=set(sources)-set(orig)
assert len(changed)==26 and len(shared)==26
assert all(re.fullmatch(r'PathEvenFiniteGapQ\d+B[01]Coeff',n) for n in changed)
affected=set(changed)
while True:
    more={n for n,ds in deps.items() if ds&affected}-affected
    if not more:break
    affected|=more
assert len(affected)==70
expected=collections.defaultdict(list)
for line in (opt/'audit-targets.txt').read_text().splitlines():
    n,t=line.split();expected[n].append(t)
assert len(expected)==1235 and sum(map(len,expected.values()))==10173
spec=importlib.util.spec_from_file_location('verifier',old/'verification/certify.py')
verifier=importlib.util.module_from_spec(spec);spec.loader.exec_module(verifier)
seed=set(state['status'])-affected
assert seed<=set(orig)-changed
assert all(deps[n]<=seed for n in seed)
assert not (seed&affected)
for n in sorted(seed):
    assert finger(orig[n])==finger(sources[n])==state['status'][n]['source_sha256']
    assert (old/'fresh-certification/build/PathUAM'/(n+'.olean')).is_file()
known=set(seed)
remaining=shared|affected
while True:
    ready={n for n in remaining if deps[n]<=known}
    if not ready:break
    known|=ready
    remaining-=ready
assert shared|changed<=known
print('CP461 PREFLIGHT',json.dumps({'seed':len(seed),'shared':len(shared),'replacement':len(changed),'ready_closure':len(known-seed),'blocked_downstream':len(remaining)}),flush=True)
if preflight:raise SystemExit(0)
version=subprocess.check_output(['lean','--version'],text=True)
assert re.search(r'4\.36\.0,.*611c117b',version)
evidence.mkdir(parents=True,exist_ok=True)
build=evidence/'integration-build'
(build/'PathUAM').mkdir(parents=True)
for n in sorted(seed):
    assert finger(orig[n])==finger(sources[n])==state['status'][n]['source_sha256']
    src=old/'fresh-certification/build/PathUAM'/(n+'.olean')
    assert src.is_file()
    # All artifacts in this tree were already independently verified by cp434.restore.
    shutil.copy2(src,build/'PathUAM'/src.name)
env=os.environ.copy()
# Use only the isolated integration tree and pinned external lake dependencies.
env['LEAN_PATH']=str(build)+os.pathsep+env.get('LEAN_PATH','')
eligible=shared|affected
pending=set(eligible);passed=set(seed);results={}
deadline=time.monotonic()+30*60
initial={n:finger(p) for n,p in sources.items()}
def audit(n):
    dest=build/'PathUAM'/(n+'.olean')
    raw=evidence/(n+'.raw.txt')
    try:
        with raw.open('w') as f:
            code=subprocess.run(['lean','-j1','--root='+str(opt),'-o',str(dest),str(sources[n])],cwd=opt,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=600).returncode
    except subprocess.TimeoutExpired:code=124
    log=raw.read_text(errors='replace')
    names,bad=verifier.audit(log.splitlines())
    ok=code==0 and dest.is_file() and sorted(names)==sorted(expected[n]) and not bad and 'sorryAx' not in log and 'declaration uses' not in log
    if not ok:dest.unlink(missing_ok=True)
    return {'status':'passed' if ok else 'failed','exit':code,'audited':len(names),'expected':len(expected[n]),
            'rejected':bad,'accepted_targets':sorted(names),'source_sha256':initial[n],
            **({'olean_sha256':finger(dest)} if ok else {})}
def save():
    report={'mode':'incremental integration only; seeded unchanged original proof modules; not final fresh acceptance',
            'seed_modules':len(seed),'new_shared_passed':len(shared&passed),'replacement_passed':len(changed&passed),
            'downstream_passed':len((affected-changed)&passed),'results':results,
            'blocked':{n:sorted(deps[n]-passed) for n in sorted(pending)},
            'source_unchanged':initial=={n:finger(p) for n,p in sources.items()}}
    tmp=evidence/'integration-status.tmp';tmp.write_text(json.dumps(report,indent=2));tmp.replace(evidence/'integration-status.json')
    return report
print('CP460 SEED',len(seed),'shared',len(shared),'changed',len(changed),'affected',len(affected),flush=True)
with ThreadPoolExecutor(max_workers=2) as pool:
    while pending and time.monotonic()<deadline:
        ready=sorted((n for n in pending if deps[n]<=passed),key=lambda n:(n not in shared,n not in changed,n))
        if not ready:break
        batch=ready[:2]
        for n,res in zip(batch,pool.map(audit,batch)):
            pending.remove(n);results[n]=res
            if res['status']=='passed':passed.add(n)
            print('CP460 INTEGRATION',n,res['status'],res['audited'],'/',res['expected'],flush=True)
            if res['status']!='passed':print((evidence/(n+'.raw.txt')).read_text(errors='replace')[-15000:],flush=True)
        save()
        # Stop on actual errors to avoid multiplying a common import error.
        if any(results[n]['status']!='passed' for n in batch):break
report=save()
# Preserve only newly integrated artifacts, not the original seed cache.
for n in seed:(build/'PathUAM'/(n+'.olean')).unlink()
print('CP460 INTEGRATION SUMMARY',json.dumps({k:v for k,v in report.items() if k not in ('results','blocked')}),flush=True)
assert report['source_unchanged']
if not (shared|changed)<=passed or any(v['status']!='passed' for v in results.values()):raise SystemExit(1)
