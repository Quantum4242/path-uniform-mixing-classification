"""CP486: only the first ready cross-sector module. Restore its exact ancestors.
No other sector or aggregate is compiled."""
import collections,hashlib,json,os,re,shutil,subprocess,sys,zipfile
from pathlib import Path
from cp434 import digest
d,w,e=map(lambda p:Path(p).resolve(),sys.argv[1:4]);mode=sys.argv[4]
planned=['PathGridFiniteEvenCases1','PathGridFiniteEvenCases3Early']
src={p.stem:p for p in (w/'PathUAM').glob('*.lean')}
deps={n:set(re.findall(r'^import PathUAM\.(\w+)\s*$',p.read_text(),re.M)) for n,p in src.items()}
targets=collections.defaultdict(list)
for l in (w/'audit-targets.txt').read_text().splitlines():
    if l.strip():n,t=l.split();targets[n].append(t)
assert len(src)==1237 and all(targets[n] for n in planned)
need=set().union(*(deps[n] for n in planned))
while True:
    more=set().union(*(deps[n] for n in need))-need
    if not more:break
    need|=more
assert len(need)==584 and not(set(planned)&need)
lib=e/'build'/'PathUAM';rp=e/'cp486-restore.json'
def audit(raw,expected):
    rows=re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",raw)
    got=sorted(n for n,_ in rows)
    assert got==sorted(expected) and 'sorryAx' not in raw and 'declaration uses' not in raw
    assert all({x.strip() for x in a.split(',') if x.strip()}<={'propext','Classical.choice','Quot.sound'} for _,a in rows)
    return got
if mode=='restore':
    m=json.loads((e/'cp479-restore.json').read_text());known=set(m['known'])
    assert len(known)==417 and m['source_manifest_sha256']==digest(w/'SHA256SUMS')
    assert all(digest(lib/(n+'.olean'))==h for n,h in m['known_olean_sha256'].items())
    assert len(need&known)==320 and len(need-known)==264
    for i,h,count in [(2,'8712b7d5062e47b3622207dedaa0a312ec4cc46952a0bcfb5359dc84564aaca0',81),(3,'70fb5025615ecc67fd2f7715ce2aafb2e3ce18e4965ffc256fe23bf754b0234a',80),(4,'4099f003905dcf67565d667f073b19eadb1bf077c4ab50c43c4a26eb9df3e491',23),(5,'9d3bd2bfdc556433e7ce7ce6ca524a47ec19048c085883cd4c9e849499a47b82',47),(6,'4ceb7657fc4374a60d0a8f1243a57abcbf5b92b905a90ebf79547d4036107019',0),(7,'5bd1f33cc29aa7c7b97a1407af09fbe0253e9138ddfb33ce78c0bd8ede5d2850',29)]:
        p=d/f'sector{i}.zip';assert digest(p)==h
        with zipfile.ZipFile(p) as z:
            rep=json.loads(z.read('cp479-restore.json'));state=json.loads(z.read('cp479-state.json'))
            assert state['manifest_sha256']==hashlib.sha256(z.read('cp479-restore.json')).hexdigest()
            assert rep['shard']==i and rep['known_olean_sha256']==m['known_olean_sha256'] and rep['all_shards']==m['all_shards']
            assert rep['source_manifest_sha256']==m['source_manifest_sha256']
            rs=state['results'];assert set(rs)==set(m['all_shards'][i]) and all(v['accepted'] for v in rs.values())
            use=set(rs)&need;assert len(use)==count and not(use&known)
            for n in use:
                v=rs[n];assert v['exit']==0 and digest(src[n])==v['source_sha256'] and audit(z.read(n+'.log').decode(),targets[n])==v['accepted_targets']
                b=z.read('accepted/'+n+'.olean');assert hashlib.sha256(b).hexdigest()==v['olean_sha256'] and len(b)==v['olean_bytes']
                (lib/(n+'.olean')).write_bytes(b)
            known|=use
    # Restore the five required cross-sector ancestors from actual passed evidence.
    for file,h,pre in [('cross70.zip','457b15e65a54e285882653a7d9de09c0ce0139a535821efb157b71abd5aefb53','cp484'),('cross5.zip','bc7ad2e418261ff5672bfa47e94bd0336fdd79abdbd46eaf4d8d461f0df69f34','cp484b'),('cross3.zip','df114b240a8c563e5abd38726ea4c207c4e98ebee509b3d4d294bf4100439c64','cp485')]:
        p=d/file;assert digest(p)==h
        with zipfile.ZipFile(p) as z:
            rep=json.loads(z.read(pre+'-restore.json'));rs=json.loads(z.read(pre+'-results.json'))
            assert rep['source_manifest_sha256']==m['source_manifest_sha256']
            for n,v in rs.items():
                if n not in need:continue
                assert n not in known and deps[n]<=rep['ancestors'].keys()
                assert all(k in known and digest(lib/(k+'.olean'))==hh for k,hh in rep['ancestors'].items() if k in need)
                assert v['accepted'] and v['exit']==0 and digest(src[n])==v['source_sha256']
                assert audit(z.read(n+'.log').decode(),targets[n])==v['accepted_targets']
                b=z.read('cross-accepted/'+n+'.olean');assert hashlib.sha256(b).hexdigest()==v['olean_sha256'] and len(b)==v['olean_bytes']
                (lib/(n+'.olean')).write_bytes(b);known.add(n)
    assert need<=known and all(deps[n]<=need for n in need)
    for p in lib.glob('*.olean'):
        if p.stem not in need:p.unlink()
    assert {p.stem for p in lib.glob('*.olean')}==need
    rp.write_text(json.dumps({'source_manifest_sha256':digest(w/'SHA256SUMS'),'planned':planned,'ancestors':{n:digest(lib/(n+'.olean')) for n in sorted(need)}},indent=2))
    print('CP486 RESTORED',len(need),'exact ancestors; no sector compilation',flush=True)
elif mode=='compile':
    rep=json.loads(rp.read_text());assert set(rep['ancestors'])==need and rep['planned']==planned
    assert rep['source_manifest_sha256']==digest(w/'SHA256SUMS') and all(digest(lib/(n+'.olean'))==h for n,h in rep['ancestors'].items())
    env=os.environ.copy();env['LEAN_PATH']=str(lib.parent)+os.pathsep+env.get('LEAN_PATH','')
    ver=subprocess.check_output(['lean','--version'],cwd=w,env=env,text=True);assert re.search(r'4\.36\.0,.*611c117b',ver);(e/'version.txt').write_text(ver)
    out=e/'cross-accepted';out.mkdir();results={}
    measure=Path(__file__).resolve().parent/'cp462_measure.py'
    for target in planned:
        dest=out/(target+'.olean');raw=e/(target+'.log')
        with raw.open('w') as log:
            try:rc=subprocess.run([sys.executable,str(measure),str(e/(target+'.metrics.json')),'--','lean','-j1','--root='+str(w),'-o',str(dest),str(src[target])],cwd=w,env=env,stdout=log,stderr=subprocess.STDOUT,timeout=600).returncode
            except subprocess.TimeoutExpired:rc=124
        got=[];err=None
        try:got=audit(raw.read_text(),targets[target])
        except AssertionError:err='audit mismatch'
        ok=rc==0 and err is None and dest.is_file()
        v={'accepted':ok,'exit':rc,'audited':len(got),'expected':len(targets[target]),'accepted_targets':got,'source_sha256':digest(src[target]),'error':err}
        if ok:v.update(olean_sha256=digest(dest),olean_bytes=dest.stat().st_size,metrics=json.loads((e/(target+'.metrics.json')).read_text()))
        else:dest.unlink(missing_ok=True)
        results[target]=v
        (e/'cp486-results.json').write_text(json.dumps(results,indent=2))
        print('CP486 CROSS',target,json.dumps(v),flush=True)
    assert all(v['accepted'] for v in results.values())
else:raise ValueError(mode)
