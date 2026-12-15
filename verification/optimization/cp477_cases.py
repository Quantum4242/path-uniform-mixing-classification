"""Resume the exact CP475 formal candidate and compile disjoint ready Cases.
The original fresh lineage and optimization proof state remain separate.
Only the 350 unaffected old seed modules and four accepted formal modules
are restored. No affected original oleans or isolated candidates are used.
"""
import collections,hashlib,importlib.util,io,json,os,re,shutil,subprocess,sys,zipfile
from pathlib import Path
from cp434 import extract,digest
D,w,ev=map(lambda p:Path(p).resolve(),sys.argv[1:4])
mode=sys.argv[4]; shard=int(sys.argv[5])
pin=json.loads((Path(__file__).parent/'cp477_plan.json').read_text())
assert 0<=shard<4
sha=lambda b:hashlib.sha256(b).hexdigest()
planned=pin['shards'][shard]
def manifest(w):
    src={p.stem:p for p in (w/'PathUAM').glob('*.lean')}
    deps={n:set(re.findall(r'^import PathUAM\.(\w+)\s*$',p.read_text(),re.M)) for n,p in src.items()}
    targets=collections.defaultdict(list)
    for l in (w/'audit-targets.txt').read_text().splitlines():
        if l.strip():n,t=l.split();targets[n].append(t)
    assert len(src)==1237 and sum(map(len,targets.values()))==10317 and len({t for ts in targets.values() for t in ts})==10317
    return src,deps,targets
def check_audit(raw,targets):
    rows=re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",raw)
    got=sorted(n for n,_ in rows)
    assert got==sorted(targets)
    assert all({x.strip() for x in ax.split(',') if x.strip()}<={'propext','Classical.choice','Quot.sound'} for _,ax in rows)
    assert 'sorryAx' not in raw and 'declaration uses' not in raw
    return got
def restore():
    assert not w.exists() and not ev.exists()
    ev.mkdir(parents=True)
    for n,(_,_,_,h) in pin['artifacts'].items():assert digest(D/(n+'.zip'))==h,n
    with zipfile.ZipFile(D/'source.zip') as outer:
        assert outer.namelist()==['formal-source.zip']
        inner=D/'formal-source.zip';inner.write_bytes(outer.read('formal-source.zip'))
    extract(inner,w)
    for l in (w/'SHA256SUMS').read_text().splitlines():
        h,n=l.split(None,1);n=n.removeprefix('*').removeprefix('./');assert digest(w/n)==h,n
    assert digest(w/'verification/original-inventory.json')=='bd28f431c4c074df90829dd1bb14fe39ea07aba181cb27ceac96b50b98a06ba0'
    assert not list(w.rglob('*.olean'))
    src,deps,targets=manifest(w)
    m=json.loads((w/'verification/cp475-assembly.json').read_text())
    cases=set(m['changed_existing_modules'])-{'PathEvenFinitePilot'}
    allplanned=[n for a in pin['shards'] for n in a]
    assert len(allplanned)==len(set(allplanned))==15 and set(allplanned)==cases and sum(len(targets[n]) for n in cases)==264
    with zipfile.ZipFile(D/'original.zip') as o, zipfile.ZipFile(D/'seed.zip') as a, zipfile.ZipFile(D/'formal.zip') as f:
        state=json.loads(a.read('fresh-certification/state.json'));identity=state['identity']
        assert identity['lineage']=='49367255841-1' and identity['verifier_sha256']=='13c14fc28f1cffa26c6bc7c1fa36765fb3f2fa4923e4ebd7def0e92b654f75b9'
        assert re.search(r'4\.36\.0,.*611c117b',identity['lean_version'])
        assert len(state['status'])==972 and len(state['files'])==2917
        assert all(sha(o.read('cp433-clean-source/'+p))==h for p,h in identity['sources'].items())
        assert sha(o.read('cp433-clean-source/verification/certify.py'))==identity['verifier_sha256']
        ledger=json.loads(f.read('results.json'));passed=set(ledger['results'])
        assert passed=={'CP474Core','CP472Merge','PathEvenFinitePilot','PathEvenFiniteCyclotomic'}
        seed=set(ledger['seed']);assert seed==set(state['status'])&set(m['unaffected_modules']) and len(seed)==350
        assert all(deps[n]<=seed for n in seed)
        assert all(deps[n]<=seed|passed for n in passed|cases)
        lib=ev/'build'/'PathUAM';lib.mkdir(parents=True)
        for n in sorted(seed):
            v=state['status'][n];assert v['status']=='passed' and v['exit']==0 and not v['rejected'] and digest(src[n])==v['source_sha256']
            assert check_audit(a.read('audit/'+n+'.raw.txt').decode(),targets[n])==v['accepted_targets']
            p='fresh-certification/build/PathUAM/'+n+'.olean';b=a.read(p);assert sha(b)==state['files'][p];(lib/(n+'.olean')).write_bytes(b)
        for n,v in ledger['results'].items():
            assert v['accepted'] and v['exit']==0 and not v['rejected'] and digest(src[n])==v['source_sha256']
            assert check_audit(f.read(n+'.log').decode(),targets[n])==v['accepted_targets']
            b=f.read('build/PathUAM/'+n+'.olean');assert sha(b)==v['olean_sha256'] and len(b)==v['olean_bytes']
            (lib/(n+'.olean')).write_bytes(b)
        assert sum(v['audited'] for v in ledger['results'].values())==99
    restore_report={'seed':sorted(seed),'formal':sorted(passed),'assigned':planned,'source_manifest_sha256':digest(w/'SHA256SUMS'),'seed_olean_sha256':{n:digest(lib/(n+'.olean')) for n in sorted(seed|passed)}}
    (ev/'restore.json').write_text(json.dumps(restore_report,indent=2)+'\n')
    print('CP477 RESTORE',len(seed),len(passed),planned,flush=True)
def compile_cases():
    src,deps,targets=manifest(w);lib=ev/'build'/'PathUAM';report=json.loads((ev/'restore.json').read_text())
    assert report['assigned']==planned and digest(w/'SHA256SUMS')==report['source_manifest_sha256']
    restored=set(report['seed'])|set(report['formal'])
    assert all(digest(lib/(n+'.olean'))==h for n,h in report['seed_olean_sha256'].items())
    assert all(deps[n]<=restored for n in planned) and not (set(planned)&restored)
    env=os.environ.copy();env['LEAN_PATH']=str(lib.parent)+os.pathsep+env.get('LEAN_PATH','')
    version=subprocess.check_output(['lean','--version'],cwd=w,env=env,text=True);assert re.search(r'4\.36\.0,.*611c117b',version)
    (ev/'version.txt').write_text(version)
    measure=Path(__file__).resolve().parent/'cp462_measure.py'; results={}
    evidence=ev/'accepted';evidence.mkdir()
    try:
        for n in planned:
            raw=ev/(n+'.log');dest=lib/(n+'.olean');assert not dest.exists()
            with raw.open('w') as log:
                try:rc=subprocess.run([sys.executable,str(measure),str(ev/(n+'.metrics.json')),'--','lean','-j1','--root='+str(w),'-o',str(dest),str(src[n])],cwd=w,env=env,stdout=log,stderr=subprocess.STDOUT,timeout=1800).returncode
                except subprocess.TimeoutExpired:rc=124
            got=[];error=None
            try:got=check_audit(raw.read_text(),targets[n])
            except AssertionError:error='audit mismatch'
            ok=rc==0 and error is None and dest.is_file()
            v={'accepted':ok,'exit':rc,'audited':len(got),'expected':len(targets[n]),'accepted_targets':got,'source_sha256':digest(src[n]),'error':error}
            if ok:
                v.update(olean_sha256=digest(dest),olean_bytes=dest.stat().st_size,metrics=json.loads((ev/(n+'.metrics.json')).read_text()))
                shutil.copy2(dest,evidence/(n+'.olean'))
            else:dest.unlink(missing_ok=True)
            results[n]=v
            tmp=ev/'results.tmp';tmp.write_text(json.dumps(results,indent=2)+'\n');tmp.replace(ev/'results.json')
            print('CP477 FORMAL',n,json.dumps({k:x for k,x in v.items() if k!='accepted_targets'}),flush=True)
    finally:
        # Reused objects are never uploaded with newly certified evidence.
        shutil.rmtree(ev/'build',ignore_errors=True)
    assert set(results)==set(planned) and all(v['accepted'] for v in results.values())
if mode=='restore':restore()
elif mode=='compile':compile_cases()
else:raise ValueError(mode)
