"""Only the four dependency-critical formal modules. Reuse unaffected verified seed.
Do not audit original production or any unaffected existing proof again."""
import hashlib,importlib.util,json,os,re,shutil,subprocess,sys
from pathlib import Path
orig,w,ev=map(lambda x:Path(x).resolve(),sys.argv[1:4]);ev.mkdir(parents=True,exist_ok=True)
m=json.loads((w/'verification/cp475-assembly.json').read_text())
state=json.loads((orig/'fresh-certification/state.json').read_text())
src={p.stem:p for p in (w/'PathUAM').glob('*.lean')}
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
deps={n:set(re.findall(r'^import PathUAM\.(\w+)\s*$',p.read_text(),re.M)) for n,p in src.items()}
seed=set(state['status'])&set(m['unaffected_modules']);assert len(seed)==350 and all(deps[n]<=seed for n in seed)
lib=ev/'build'/'PathUAM';lib.mkdir(parents=True)
for n in sorted(seed):
    p=orig/'fresh-certification/build/PathUAM'/(n+'.olean')
    assert sha(src[n])==state['status'][n]['source_sha256'] and sha(p)==state['files'][str(p.relative_to(orig))]
    shutil.copy2(p,lib/(n+'.olean'))
targets={n:[] for n in src}
for line in (w/'audit-targets.txt').read_text().splitlines():
    if line.strip():n,t=line.split();targets[n].append(t)
spec=importlib.util.spec_from_file_location('verifier',orig/'verification/certify.py');verifier=importlib.util.module_from_spec(spec);spec.loader.exec_module(verifier)
measure=Path(__file__).resolve().parent/'cp462_measure.py'
env=os.environ.copy();env['LEAN_PATH']=str(lib.parent)+os.pathsep+env.get('LEAN_PATH','')
version=subprocess.check_output(['lean','--version'],cwd=w,env=env,text=True);assert re.search(r'4\.36\.0,.*611c117b',version)
(ev/'version.txt').write_text(version)
planned=['CP474Core','CP472Merge','PathEvenFinitePilot','PathEvenFiniteCyclotomic'];passed=set(seed);results={}
for n in planned:
    assert deps[n]<=passed,(n,deps[n]-passed)
    dest=lib/(n+'.olean');raw=ev/(n+'.log')
    with raw.open('w') as log:
        try:rc=subprocess.run([sys.executable,str(measure),str(ev/(n+'.metrics.json')),'--','lean','-j1','--root='+str(w),'-o',str(dest),str(src[n])],cwd=w,env=env,stdout=log,stderr=subprocess.STDOUT,timeout=600).returncode
        except subprocess.TimeoutExpired:rc=124
    text=raw.read_text();got,bad=verifier.audit(text.splitlines())
    ok=rc==0 and sorted(got)==sorted(targets[n]) and not bad and 'sorryAx' not in text and 'declaration uses' not in text and dest.is_file()
    results[n]={'accepted':ok,'exit':rc,'audited':len(got),'expected':len(targets[n]),'accepted_targets':sorted(got),'rejected':bad,'source_sha256':sha(src[n])}
    if ok:
        passed.add(n);results[n].update(olean_sha256=sha(dest),olean_bytes=dest.stat().st_size,metrics=json.loads((ev/(n+'.metrics.json')).read_text()))
    else:dest.unlink(missing_ok=True)
    (ev/'results.json').write_text(json.dumps({'mode':'formal-incremental; not complete clean audit','seed':sorted(seed),'results':results},indent=2)+'\n')
    print('CP475 FORMAL',n,json.dumps(results[n]),flush=True)
    if not ok:break
# Upload only new proof products, not the reused seed.
for n in seed:(lib/(n+'.olean')).unlink()
assert set(results)==set(planned) and all(x['accepted'] for x in results.values())
