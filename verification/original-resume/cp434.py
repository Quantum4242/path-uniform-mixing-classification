#!/usr/bin/env python3
"""CP434: source-only statistics and strict checkpoint restore, no Lean build.
Keep the existing verifier identity unchanged. This is not a certification."""
import argparse, hashlib, importlib.util, json, re, shutil, stat, tempfile, zipfile
from collections import Counter, defaultdict
from pathlib import Path, PurePosixPath
def require(ok, why):
    if not ok: raise ValueError(str(why))
def digest(p):
    h=hashlib.sha256()
    with p.open('rb') as f:
        for chunk in iter(lambda:f.read(1024*1024),b''):h.update(chunk)
    return h.hexdigest()
def extract(zpath, dest, allowed=None):
    seen=set()
    with zipfile.ZipFile(zpath) as z:
        require(sum(x.file_size for x in z.infolist())<=4*1024**3,'archive too large')
        for x in z.infolist():
            p=PurePosixPath(x.filename)
            require(p.parts and not p.is_absolute() and '..' not in p.parts and '\\' not in x.filename,'unsafe path')
            require(allowed is None or p.parts[0] in allowed,'unexpected archive root')
            key=str(p)
            require(key not in seen and not stat.S_ISLNK(x.external_attr>>16),'duplicate or symlink')
            seen.add(key)
            target=dest.joinpath(*p.parts)
            if x.is_dir():target.mkdir(parents=True,exist_ok=True)
            else:
                target.parent.mkdir(parents=True,exist_ok=True)
                with z.open(x) as src,target.open('xb') as dst:shutil.copyfileobj(src,dst)
def workspace(w):
    src={p.stem:p for p in (w/'PathUAM').glob('*.lean')}
    require(len(src)==1209,'source module count')
    tracked={str(p.relative_to(w)):digest(p) for p in [*src.values(),*[w/n for n in ('PathUAM.lean','audit-targets.txt','lean-toolchain','lake-manifest.json','lakefile.toml')]]}
    deps={n:set(re.findall(r'^import PathUAM\.(\w+)\s*$',p.read_text(encoding='utf-8-sig'),re.M)) for n,p in src.items()}
    require(all(d<=set(src) for d in deps.values()),'missing project import')
    require(set(re.findall(r'^import PathUAM\.(\w+)\s*$',(w/'PathUAM.lean').read_text(encoding='utf-8-sig'),re.M))==set(src),'root imports')
    expected=defaultdict(list)
    for line in (w/'audit-targets.txt').read_text(encoding='utf-8-sig').splitlines():
        if line.strip():
            n,t=line.split();expected[n].append(t)
    names=[t for ts in expected.values() for t in ts]
    require(set(expected)==set(src) and len(names)==len(set(names)),'named inventory')
    return src,tracked,deps,expected
def restore(w,zpath,sha,lineage):
    require(re.fullmatch('[0-9a-f]{64}',sha) and digest(zpath)==sha,'ZIP SHA256 mismatch')
    require(not (w/'fresh-certification').exists() and not (w/'.dev-cache').exists(),'nonempty fresh state or development cache')
    require(not (w/'audit').exists() or not any((w/'audit').iterdir()),'audit not empty')
    require(not list((w/'PathUAM').rglob('*.olean')) and not list((w/'.lake/build').rglob('*.olean')),'project proof cache')
    src,tracked,deps,expected=workspace(w)
    verifier=w/'verification/certify.py'
    spec=importlib.util.spec_from_file_location('pinned_verifier',verifier)
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
    with tempfile.TemporaryDirectory(prefix='.restore-',dir=w) as td:
        stage=Path(td)
        extract(zpath,stage,{'fresh-certification','audit'})
        state=json.loads((stage/'fresh-certification/state.json').read_text())
        ident=state['identity'];status=state['status']
        require(ident['lineage']==lineage and ident['sources']==tracked and ident['verifier_sha256']==digest(verifier),'checkpoint identity')
        require(re.search(r'4\.36\.0,.*611c117b',ident['lean_version']),'Lean identity')
        actual={str(p.relative_to(stage)):digest(p) for d in ('fresh-certification/build','audit') for p in sorted((stage/d).rglob('*')) if p.is_file()}
        require(actual==state['files'],'output inventory mismatch')
        require(set(status)<=set(src),'unknown module')
        require({p.stem for p in (stage/'fresh-certification/build/PathUAM').glob('*.olean')}==set(status),'compiled inventory mismatch')
        for n,v in status.items():
            require(deps[n]<=set(status),'dependency closure '+n)
            require(v['status']=='passed' and v['exit']==0 and not v['rejected'] and v['source_sha256']==tracked['PathUAM/'+n+'.lean'],'module metadata '+n)
            raw=(stage/'audit'/(n+'.raw.txt')).read_text()
            got,bad=module.audit(raw.splitlines())
            require(not bad and 'sorryAx' not in raw and 'declaration uses' not in raw,'axiom report '+n)
            require(sorted(got)==sorted(expected[n])==v['accepted_targets'] and v['audited']==v['expected']==len(got),'audit targets '+n)
        require(not (stage/'audit/certification-ledger.json').exists(),'unexpected aggregate; restore only intermediate checkpoints')
        if (w/'audit').exists():(w/'audit').rmdir()
        (stage/'audit').rename(w/'audit')
        try:(stage/'fresh-certification').rename(w/'fresh-certification')
        except BaseException:
            (w/'audit').rename(stage/'audit')
            raise
    return len(status)
def analyze(w,graph):
    src,tracked,deps,expected=workspace(w)
    passed=set(json.loads((w/'fresh-certification/state.json').read_text())['status'])
    remaining=set(src)-passed
    ready=sorted(n for n in remaining if deps[n]<=passed)
    old=json.loads(graph.read_text())
    estimates=old['remaining']
    require(remaining<=set(estimates),'graph baseline mismatch')
    bins=[{'estimated_seconds':0,'modules':[]} for _ in range(4)]
    for n in sorted(ready,key=lambda n:(-estimates[n]['estimated_seconds'],n)):
        b=min(bins,key=lambda x:x['estimated_seconds'])
        b['modules'].append(n);b['estimated_seconds']+=estimates[n]['estimated_seconds']
    roles=defaultdict(lambda:{'modules':0,'lines':0,'bytes':0,'targets':0})
    templates=defaultdict(list)
    lines=Counter()
    for n,p in src.items():
        raw=p.read_bytes();s=raw.decode('utf-8-sig')
        family=re.sub(r'\d+','N',n)
        a=roles[family];a['modules']+=1;a['lines']+=len(raw.splitlines());a['bytes']+=len(raw);a['targets']+=len(expected[n])
        # A lexical heuristic only. Numeric normalization does not establish equivalence.
        normalized=re.sub(r'\d+','N',s)
        normalized=re.sub(r'\s+',' ',normalized).strip()
        templates[hashlib.sha256(normalized.encode()).hexdigest()].append(n)
        for l in s.splitlines():
            l=re.sub(r'\d+','N',l.strip())
            if len(l)>20 and not l.startswith(('--','/-','import ','#print ')):lines[l]+=1
    root=w/'PathUAM.lean'
    return {'status':'static analysis only, no new kernel results','modules':len(src),'lean_lines_including_root':sum(a['lines'] for a in roles.values())+len(root.read_bytes().splitlines()),'lean_bytes_including_root':sum(a['bytes'] for a in roles.values())+root.stat().st_size,'roles':sorted([{'family':n,**v} for n,v in roles.items()],key=lambda x:-x['lines']),'largest_modules':sorted([{'module':n,'lines':len(p.read_bytes().splitlines())} for n,p in src.items()],key=lambda x:-x['lines'])[:30],'lexically_matching_template_groups':sorted([v for v in templates.values() if len(v)>1],key=len,reverse=True),'repeated_normalized_lines':lines.most_common(30),'restored_modules':len(passed),'remaining_modules':len(remaining),'ready_modules':len(ready),'four_shards_ready_only':bins,'matched_timing_count':sum(estimates[n]['matched_family'] for n in ready),'caveat':'Shards are disjoint and dependency-ready only, not a deployed scheduler or merge protocol. Timing is a historical estimate. Lexical matches are not mathematical equivalence.'}
def selftest():
    with tempfile.TemporaryDirectory() as d:
        p=Path(d);z=p/'bad.zip'
        with zipfile.ZipFile(z,'w') as f:f.writestr('../escape','bad')
        try:extract(z,p/'out')
        except ValueError:pass
        else:raise AssertionError('unsafe archive accepted')
        require(not (p.parent/'escape').exists(),'escape created')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('workspace',type=Path);p.add_argument('checkpoint',type=Path);p.add_argument('sha256');p.add_argument('lineage');p.add_argument('graph',type=Path);p.add_argument('report',type=Path);a=p.parse_args()
    selftest()
    try:restore(a.workspace,a.checkpoint,'0'*64,a.lineage)
    except ValueError as e:require('SHA256' in str(e),'wrong negative-test failure')
    else:raise AssertionError('tampered digest accepted')
    count=restore(a.workspace,a.checkpoint,a.sha256,a.lineage)
    print('CP434 SAFE RESTORE',count,flush=True)
    result=analyze(a.workspace,a.graph)
    a.report.write_text(json.dumps(result,indent=2))
    print('CP434 SUMMARY',json.dumps({k:v for k,v in result.items() if k not in ('roles','largest_modules','lexically_matching_template_groups','repeated_normalized_lines','four_shards_ready_only')}))
    print('CP434 TOP ROLES',json.dumps(result['roles'][:12]))
    print('CP434 TEMPLATES',json.dumps([len(v) for v in result['lexically_matching_template_groups'][:15]]))
    print('CP434 SHARDS',json.dumps([{'modules':len(b['modules']),'estimated_seconds':b['estimated_seconds']} for b in result['four_shards_ready_only']]))
