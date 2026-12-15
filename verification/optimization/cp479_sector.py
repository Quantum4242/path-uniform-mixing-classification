"""CP479: exact CP475 formal source, 417 accepted dependency objects, and
765 disjoint sector modules. Persist each newly accepted object atomically;
never change mathematical sources or mix affected original objects.
"""
import collections,hashlib,json,os,re,shutil,subprocess,sys,time,zipfile
from pathlib import Path
from cp434 import digest
D,w,ev=map(lambda p:Path(p).resolve(),sys.argv[1:4])
mode=sys.argv[4];shard=int(sys.argv[5])
plan=json.loads((Path(__file__).parent/'cp479_plan.json').read_text())
assert 0<=shard<8
src={p.stem:p for p in (w/'PathUAM').glob('*.lean')}
deps={n:set(re.findall(r'^import PathUAM\.(\w+)\s*$',p.read_text(),re.M)) for n,p in src.items()}
targets=collections.defaultdict(list)
for l in (w/'audit-targets.txt').read_text().splitlines():
    if l.strip():n,t=l.split();targets[n].append(t)
assert len(src)==1237 and sum(map(len,targets.values()))==10317
assembly=json.loads((w/'verification/cp475-assembly.json').read_text())
lib=ev/'build'/'PathUAM';accepted=ev/'accepted'
sha=lambda b:hashlib.sha256(b).hexdigest()
def audit(raw,expected):
    rows=re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",raw)
    got=sorted(n for n,_ in rows)
    assert got==sorted(expected)
    assert all({x.strip() for x in a.split(',') if x.strip()}<={'propext','Classical.choice','Quot.sound'} for _,a in rows)
    assert 'sorryAx' not in raw and 'declaration uses' not in raw
    return got
def atomic(p,obj):
    t=p.with_suffix('.tmp');t.write_text(json.dumps(obj,indent=2)+'\n');t.replace(p)
def read(p):return json.loads(p.read_text())
def verify_object(z,n,v):
    assert v['accepted'] and v['exit']==0 and v['audited']==v['expected']==len(targets[n])
    assert digest(src[n])==v['source_sha256']
    assert audit(z.read(n+'.log').decode(),targets[n])==v['accepted_targets']
    b=z.read('accepted/'+n+'.olean')
    assert sha(b)==v['olean_sha256'] and len(b)==v['olean_bytes']
    assert not (lib/(n+'.olean')).exists()
    (lib/(n+'.olean')).write_bytes(b)
if mode=='restore':
    previous=read(ev/'cp478-restore.json')
    old=read(ev/'restore.json')
    known=set(previous['restored'])
    assert len(known)==380 and previous['source_manifest_sha256']==digest(w/'SHA256SUMS')
    assert all(digest(lib/(n+'.olean'))==v for n,v in previous['restored_olean_sha256'].items())
    assert set(old['seed'])|set(old['formal'])<=known
    for key,(_,_,_,h) in plan['pins'].items():assert digest(D/(key+'.zip'))==h
    prior_case=set()
    for i in range(4):
        with zipfile.ZipFile(D/f'case{i}.zip') as z:
            rep=json.loads(z.read('restore.json'));res=json.loads(z.read('results.json'))
            assert rep['source_manifest_sha256']==previous['source_manifest_sha256']
            assert set(rep['seed'])|set(rep['formal'])==set(old['seed'])|set(old['formal'])
            assert rep['seed_olean_sha256']==old['seed_olean_sha256']
            assert set(rep['assigned'])==set(res) and not(set(res)&known)
            for n,v in res.items():
                assert deps[n]<=set(rep['seed'])|set(rep['formal'])
                verify_object(z,n,v);known.add(n);prior_case.add(n)
    assert len(prior_case)==15 and sum(len(targets[n]) for n in prior_case)==264
    with zipfile.ZipFile(D/'pilot.zip') as z:
        rep=json.loads(z.read('cp478-restore.json'));res=json.loads(z.read('results.json'))
        assert rep==previous
        assert set(rep['planned'])==set(res) and not(set(res)&known)
        pilot_done=set(rep['restored'])
        for wave in rep['waves']:
            assert all(deps[n]<=pilot_done for n in wave)
            for n in wave:verify_object(z,n,res[n]);known.add(n)
            pilot_done.update(wave)
        assert len(res)==22 and sum(len(targets[n]) for n in res)==28
    assert len(known)==417 and sum(len(targets[n]) for n in known)==8681
    assert all(deps[n]<=known for n in known)
    unaffected=set(assembly['unaffected_modules'])-known
    assert len(unaffected)==39 and sum(len(targets[n]) for n in unaffected)==192
    pending=set(src)-known-unaffected
    groups=collections.defaultdict(set)
    for n in pending:
        m=re.search(r'Q(\d+)B([01])',n)
        groups[m[1]+'b'+m[2] if m else 'cross'].add(n)
    cross=groups.pop('cross')
    assert len(cross)==16 and sum(len(targets[n]) for n in cross)==29
    assert set(groups)=={k for a in plan['shards'] for k in a}
    assert all(deps[n]<=known|v for v in groups.values() for n in v)
    all_planned=[]
    for i,ss in enumerate(plan['shards']):
        remaining=set().union(*(groups[k] for k in ss))
        assert len(remaining)==plan['module_counts'][i] and sum(len(targets[n]) for n in remaining)==plan['target_counts'][i]
        seen=set(known);order=[]
        while remaining:
            ready=sorted(n for n in remaining if deps[n]<=seen)
            assert ready
            order+=ready;seen.update(ready);remaining-=set(ready)
        all_planned.append(order)
    assert sum(map(len,all_planned))==765 and len(set().union(*map(set,all_planned)))==765
    manifest={'source_manifest_sha256':digest(w/'SHA256SUMS'),'shard':shard,'known':sorted(known),'known_olean_sha256':{n:digest(lib/(n+'.olean')) for n in sorted(known)},'planned':all_planned[shard],'all_shards':all_planned,'cross':sorted(cross),'unaffected_waiting':sorted(unaffected)}
    atomic(ev/'cp479-restore.json',manifest)
    accepted.mkdir()
    atomic(ev/'cp479-state.json',{'manifest_sha256':digest(ev/'cp479-restore.json'),'results':{}})
    print('CP479 RESTORE',len(known),'modules; shard',shard,len(manifest['planned']),'new modules',flush=True)
elif mode in ('slice','finish'):
    rep=read(ev/'cp479-restore.json');state=read(ev/'cp479-state.json')
    assert rep['shard']==shard and state['manifest_sha256']==digest(ev/'cp479-restore.json')
    assert digest(w/'SHA256SUMS')==rep['source_manifest_sha256']
    known=set(rep['known']);planned=rep['planned'];results=state['results']
    assert set(results)<=set(planned) and not(known&set(planned))
    assert all(digest(lib/(n+'.olean'))==h for n,h in rep['known_olean_sha256'].items())
    for n,v in results.items():
        if v['accepted']:
            assert digest(src[n])==v['source_sha256']
            assert digest(lib/(n+'.olean'))==digest(accepted/(n+'.olean'))==v['olean_sha256']
            assert audit((ev/(n+'.log')).read_text(),targets[n])==v['accepted_targets']
            known.add(n)
    assert all(deps[n]<=known for n in known)
    if mode=='finish':
        for l in (w/'SHA256SUMS').read_text().splitlines():
            h,n=l.split(None,1);n=n.removeprefix('*').removeprefix('./');assert digest(w/n)==h,n
        summary={'shard':shard,'planned':len(planned),'accepted':sum(v['accepted'] for v in results.values()),'failed':sorted(n for n,v in results.items() if not v['accepted']),'pending':sorted(set(planned)-set(results)),'targets':sum(v.get('audited',0) for v in results.values() if v['accepted']),'wall_seconds':sum(v['metrics']['wall_seconds'] for v in results.values() if v['accepted']),'cpu_seconds':sum(v['metrics']['cpu_user_seconds']+v['metrics']['cpu_system_seconds'] for v in results.values() if v['accepted']),'olean_bytes':sum(v['olean_bytes'] for v in results.values() if v['accepted'])}
        atomic(ev/'cp479-summary.json',summary);print('CP479 SHARD',json.dumps(summary),flush=True)
        assert set(results)==set(planned) and all(v['accepted'] for v in results.values())
    else:
        assert len(sys.argv)==7
        deadline=time.monotonic()+int(sys.argv[6])
        before=len(results)
        env=os.environ.copy();env['LEAN_PATH']=str(lib.parent)+os.pathsep+env.get('LEAN_PATH','')
        version=subprocess.check_output(['lean','--version'],cwd=w,env=env,text=True);assert re.search(r'4\.36\.0,.*611c117b',version)
        (ev/'version.txt').write_text(version)
        measure=Path(__file__).resolve().parent/'cp462_measure.py'
        for n in planned:
            if n in results:continue
            if time.monotonic()>=deadline:break
            if not deps[n]<=known:continue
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
                v.update(olean_sha256=digest(dest),olean_bytes=dest.stat().st_size,metrics=read(ev/(n+'.metrics.json')))
                tmp=accepted/(n+'.tmp');shutil.copy2(dest,tmp);tmp.replace(accepted/(n+'.olean'));known.add(n)
            else:dest.unlink(missing_ok=True)
            results[n]=v;atomic(ev/'cp479-state.json',state)
            print('CP479 FORMAL',n,json.dumps({k:x for k,x in v.items() if k!='accepted_targets'}),flush=True)
        # Only mark terminal blocked modules when there is no runnable remaining module.
        remaining=set(planned)-set(results)
        if remaining and not any(deps[n]<=known for n in remaining):
            for n in sorted(remaining):results[n]={'accepted':False,'blocked_by':sorted(deps[n]-known)}
            atomic(ev/'cp479-state.json',state)
        print('CP479 CHECKPOINT',shard,sum(v['accepted'] for v in results.values()),'/',len(planned),flush=True)
        if len(results)>before:
            with open(os.environ['GITHUB_OUTPUT'],'a') as f:f.write('checkpoint=true\n')
else:raise ValueError(mode)
