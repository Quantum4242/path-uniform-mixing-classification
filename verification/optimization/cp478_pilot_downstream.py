"""CP478: reuse verified CP477 dependency seed and CP461 unaffected shared modules.
Compile only the 22 affected Pilot downstream units, disjoint from ongoing Cases.
No mathematical source changes. No unaffected old unit is recompiled.
"""
import collections,hashlib,json,os,re,shutil,subprocess,sys,zipfile
from pathlib import Path
from cp434 import digest
D,w,ev=map(lambda p:Path(p).resolve(),sys.argv[1:4])
mode=sys.argv[4];plan=json.loads((Path(__file__).parent/'cp478_plan.json').read_text())
waves=plan['waves'];planned=[n for wave in waves for n in wave]
src={p.stem:p for p in (w/'PathUAM').glob('*.lean')}
deps={n:set(re.findall(r'^import PathUAM\.(\w+)\s*$',p.read_text(),re.M)) for n,p in src.items()}
targets=collections.defaultdict(list)
for l in (w/'audit-targets.txt').read_text().splitlines():
    if l.strip():n,t=l.split();targets[n].append(t)
assert len(src)==1237 and sum(map(len,targets.values()))==10317
assert len(planned)==len(set(planned))==22 and sum(len(targets[n]) for n in planned)==28
m=json.loads((w/'verification/cp475-assembly.json').read_text());unaffected=set(m['unaffected_modules'])
cases=set(m['changed_existing_modules'])-{'PathEvenFinitePilot'}
assert not(set(planned)&(unaffected|cases))
lib=ev/'build'/'PathUAM'
sha=lambda b:hashlib.sha256(b).hexdigest()
def audit(raw,expected):
    rows=re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",raw)
    got=sorted(n for n,_ in rows)
    assert got==sorted(expected)
    assert all({x.strip() for x in ax.split(',') if x.strip()}<={'propext','Classical.choice','Quot.sound'} for _,ax in rows)
    assert 'sorryAx' not in raw and 'declaration uses' not in raw
    return got
if mode=='restore':
    rep=json.loads((ev/'restore.json').read_text())
    old=set(rep['seed'])|set(rep['formal']);assert len(old)==354
    assert all(digest(lib/(n+'.olean'))==h for n,h in rep['seed_olean_sha256'].items())
    assert digest(D/'shared.zip')==plan['cp461']['sha256']
    with zipfile.ZipFile(D/'shared.zip') as z:
        led=json.loads(z.read('integration/integration-status.json'))
        add=set(led['results'])&unaffected
        assert len(add)==26 and not(add&old) and sum(len(targets[n]) for n in add)==216
        assert all(deps[n]<=old|add for n in add)
        for n in sorted(add):
            v=led['results'][n]
            assert v['status']=='passed' and v['exit']==0 and not v['rejected']
            assert digest(src[n])==v['source_sha256']
            assert audit(z.read('integration/'+n+'.raw.txt').decode(),targets[n])==v['accepted_targets']
            b=z.read('integration/integration-build/PathUAM/'+n+'.olean')
            assert sha(b)==v['olean_sha256']
            (lib/(n+'.olean')).write_bytes(b)
    known=old|add
    assert len(known)==380 and sum(len(targets[n]) for n in known)==8389
    assert sum((lib/(n+'.olean')).stat().st_size for n in add)==20654144
    for wave in waves:
        assert all(deps[n]<=known for n in wave)
        known.update(wave)
    report={'source_manifest_sha256':digest(w/'SHA256SUMS'),'restored':sorted(old|add),'restored_shared':sorted(add),'restored_olean_sha256':{n:digest(lib/(n+'.olean')) for n in sorted(old|add)},'planned':planned,'waves':waves}
    (ev/'cp478-restore.json').write_text(json.dumps(report,indent=2)+'\n')
    print('CP478 RESTORED 380 modules, 8389 targets; 22 new affected Pilot downstream units in five waves',flush=True)
elif mode=='compile':
    report=json.loads((ev/'cp478-restore.json').read_text());known=set(report['restored'])
    assert report['planned']==planned and digest(w/'SHA256SUMS')==report['source_manifest_sha256']
    assert all(digest(lib/(n+'.olean'))==h for n,h in report['restored_olean_sha256'].items())
    assert len(known)==380 and not(set(planned)&known)
    env=os.environ.copy();env['LEAN_PATH']=str(lib.parent)+os.pathsep+env.get('LEAN_PATH','')
    version=subprocess.check_output(['lean','--version'],cwd=w,env=env,text=True)
    assert re.search(r'4\.36\.0,.*611c117b',version)
    (ev/'version.txt').write_text(version)
    measure=Path(__file__).resolve().parent/'cp462_measure.py';results={}
    accepted=ev/'accepted';accepted.mkdir()
    try:
        for wave in waves:
            for n in wave:
                if not deps[n]<=known:
                    results[n]={'accepted':False,'blocked_by':sorted(deps[n]-known)}
                else:
                    raw=ev/(n+'.log');dest=lib/(n+'.olean');assert not dest.exists()
                    with raw.open('w') as log:
                        try:rc=subprocess.run([sys.executable,str(measure),str(ev/(n+'.metrics.json')),'--','lean','-j1','--root='+str(w),'-o',str(dest),str(src[n])],cwd=w,env=env,stdout=log,stderr=subprocess.STDOUT,timeout=1800).returncode
                        except subprocess.TimeoutExpired:rc=124
                    got=[];error=None
                    try:got=audit(raw.read_text(),targets[n])
                    except AssertionError:error='audit mismatch'
                    ok=rc==0 and error is None and dest.is_file()
                    v={'accepted':ok,'exit':rc,'audited':len(got),'expected':len(targets[n]),'accepted_targets':got,'source_sha256':digest(src[n]),'error':error}
                    if ok:
                        v.update(olean_sha256=digest(dest),olean_bytes=dest.stat().st_size,metrics=json.loads((ev/(n+'.metrics.json')).read_text()))
                        shutil.copy2(dest,accepted/(n+'.olean'));known.add(n)
                    else:dest.unlink(missing_ok=True)
                    results[n]=v
                tmp=ev/'results.tmp';tmp.write_text(json.dumps(results,indent=2)+'\n');tmp.replace(ev/'results.json')
                print('CP478 FORMAL',n,json.dumps({k:v for k,v in results[n].items() if k!='accepted_targets'}),flush=True)
    finally:shutil.rmtree(ev/'build',ignore_errors=True)
    assert set(results)==set(planned) and all(v['accepted'] for v in results.values())
else:raise ValueError(mode)
