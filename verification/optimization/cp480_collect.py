"""CP480: verify cumulative CP479 checkpoints against pinned CP475 source and
CP478/CP477 seed attestations. Supply at most one latest checkpoint per shard.
Read-only; do not treat a summary-only artifact as a proof checkpoint."""
import argparse,collections,hashlib,io,json,re,zipfile
from pathlib import Path
PINS={'source':('cp475-formal-source-artifact.zip','6156e82e5f3404a255ee8e300956facef750c4bd88a18b2bc13ca8f5f8dd0156'),
'pilot':('cp478-pilot-downstream.zip','95033aa8478a5c7cb74a8497dfa9d171f6ce79d3d7268d8d54ff86f6eccb7b29'),
'case0':('cp477-cases-shard0.zip','65d7631edb288f51ab019eef57ac81435aabae81a82a6e077821b36f7ad98077'),
'case1':('cp477-cases-shard1.zip','c67372cc2b897ecb7db5fd273f499d8517a9d59574aed3595c3ac6b2d6ae646e'),
'case2':('cp477-cases-shard2.zip','36cb31ae2cdded55c28fb6750fefda9d376ac35f4477309238a1fff2f0524d11'),
'case3':('cp477-cases-shard3.zip','a83284a06beb976efc19becf5d880790700ba227bcafd8fdc03ea69a5beb8d45')}
SHARDS=[["140b0"],["140b1"],["130b0","40b1","50b1","56b1"],["130b1","40b0","50b0","56b0"],["110b0","112b0","98b0"],["110b1","70b0","112b1"],["100b0","80b0","98b1"],["100b1","70b1","80b1"]]
def sha(b):return hashlib.sha256(b).hexdigest()
def open_pin(path,pin):
    with path.open('rb') as f:actual=hashlib.file_digest(f,'sha256').hexdigest()
    assert actual==pin,(path,actual,pin)
    z=zipfile.ZipFile(path)
    assert len(z.namelist())==len(set(z.namelist())),path
    return z
def j(z,n):return json.loads(z.read(n))
def check(d,checkpoints):
    zz={k:open_pin(d/n,h) for k,(n,h) in PINS.items()}
    z=zipfile.ZipFile(io.BytesIO(zz['source'].read('formal-source.zip')))
    for line in z.read('SHA256SUMS').decode().splitlines():
        h,n=line.split(None,1);assert sha(z.read(n.removeprefix('*').removeprefix('./')))==h,n
    source_manifest=sha(z.read('SHA256SUMS'))
    src={Path(n).stem:z.read(n) for n in z.namelist() if re.fullmatch(r'PathUAM/\w+\.lean',n)}
    deps={n:set(re.findall(r'^import PathUAM\.(\w+)\s*$',b.decode(),re.M)) for n,b in src.items()}
    targets=collections.defaultdict(list)
    for l in z.read('audit-targets.txt').decode().splitlines():
        if l.strip():n,t=l.split();targets[n].append(t)
    assert len(src)==1237 and sum(map(len,targets.values()))==10317
    def obj(z,n,v):
        assert v['accepted'] and v['exit']==0 and v['audited']==v['expected']==len(targets[n])
        assert sha(src[n])==v['source_sha256']
        raw=z.read(n+'.log').decode()
        rows=re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",raw)
        assert sorted(t for t,_ in rows)==sorted(targets[n])==v['accepted_targets']
        assert all({a.strip() for a in ax.split(',') if a.strip()}<={'propext','Classical.choice','Quot.sound'} for _,ax in rows)
        assert 'sorryAx' not in raw and 'declaration uses' not in raw
        b=z.read('accepted/'+n+'.olean');assert len(b)==v['olean_bytes'] and sha(b)==v['olean_sha256']
        metric=j(z,n+'.metrics.json');assert metric==v['metrics'] and metric['exit']==0
        return v['olean_sha256']
    pilot=zz['pilot'];prior=j(pilot,'cp478-restore.json')
    assert prior['source_manifest_sha256']==source_manifest
    base=dict(prior['restored_olean_sha256']);assert len(base)==380 and set(base)==set(prior['restored'])
    for key in ['case0','case1','case2','case3','pilot']:
        a=zz[key];res=j(a,'results.json')
        for n,v in res.items():
            assert n not in base;base[n]=obj(a,n,v)
    assert len(base)==417 and sum(len(targets[n]) for n in base)==8681
    assert all(deps[n]<=base.keys() for n in base)
    waiting=set(j(z,'verification/cp475-assembly.json')['unaffected_modules'])-base.keys()
    pending=set(src)-base.keys()-waiting;groups=collections.defaultdict(set)
    for n in pending:
        m=re.search(r'Q(\d+)B([01])',n);groups[m[1]+'b'+m[2] if m else 'cross'].add(n)
    cross=groups.pop('cross');assert len(waiting)==39 and len(cross)==16
    orders=[]
    for sh in SHARDS:
        todo=set().union(*(groups[k] for k in sh));known=set(base);order=[]
        while todo:
            ready=sorted(n for n in todo if deps[n]<=known);assert ready
            order+=ready;known.update(ready);todo-=set(ready)
        orders.append(order)
    assert sum(map(len,orders))==765 and len(set().union(*map(set,orders)))==765
    all_new={};stats=[];used=set()
    for shard,path,pin in checkpoints:
        assert 0<=shard<8 and shard not in used
        used.add(shard)
        with open_pin(path,pin) as a:
            manifest=j(a,'cp479-restore.json');state=j(a,'cp479-state.json')
            assert manifest['source_manifest_sha256']==source_manifest and manifest['shard']==shard
            assert manifest['known_olean_sha256']==base and set(manifest['known'])==set(base)
            assert manifest['all_shards']==orders and manifest['planned']==orders[shard]
            assert set(manifest['cross'])==cross and set(manifest['unaffected_waiting'])==waiting
            assert state['manifest_sha256']==sha(a.read('cp479-restore.json'))
            res=state['results'];assert set(res)<=set(orders[shard])
            good={n:v for n,v in res.items() if v['accepted']}
            assert not(set(good)&all_new.keys())
            assert all(deps[n]<=base.keys()|good.keys() for n in good)
            assert {Path(n).stem for n in a.namelist() if re.fullmatch(r'accepted/\w+\.olean',n)}==set(good)
            for n,v in good.items():obj(a,n,v)
            all_new.update(good)
            stats.append({'shard':shard,'sha256':pin,'passed':len(good),'planned':len(orders[shard]),'targets':sum(v['audited'] for v in good.values()),'wall_seconds':sum(v['metrics']['wall_seconds'] for v in good.values()),'cpu_seconds':sum(v['metrics']['cpu_user_seconds']+v['metrics']['cpu_system_seconds'] for v in good.values()),'failed':{n:v for n,v in res.items() if not v['accepted']},'pending':len(set(orders[shard])-set(res))})
    known=base.keys()|all_new.keys()
    ready=sorted(n for n in cross if deps[n]<=known)
    return {'source_manifest_sha256':source_manifest,'base_modules':417,'base_targets':8681,'new_modules':len(all_new),'new_targets':sum(len(targets[n]) for n in all_new),'total_modules':len(known),'total_targets':sum(len(targets[n]) for n in known),'cpu_seconds':sum(v['cpu_seconds'] for v in stats),'wall_seconds_sum':sum(v['wall_seconds'] for v in stats),'shards':stats,'missing_shards':sorted(set(range(8))-used),'cross_ready':ready,'cross_missing':{n:sorted(deps[n]-known) for n in sorted(cross)},'unaffected_waiting':sorted(waiting),'accepted_new':{n:{'source_sha256':v['source_sha256'],'olean_sha256':v['olean_sha256'],'metrics':v['metrics']} for n,v in sorted(all_new.items())}}
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('directory',type=Path);p.add_argument('--checkpoint',nargs=3,action='append',default=[],metavar=('SHARD','ZIP','SHA256'));a=p.parse_args()
    print(json.dumps(check(a.directory,[(int(i),Path(z),h) for i,z,h in a.checkpoint]),indent=2))
