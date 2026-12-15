"""Assemble optimized SOURCE ONLY from pinned original, DAG, and successful CP456
evidence. No project .olean is allowed in the deliverable. Original inputs
are never modified. New source modules join the original PathUAM build graph."""
import collections,hashlib,json,re,shutil,subprocess,sys,zipfile
from pathlib import Path
orig,dagzip,evidence,out=map(Path,sys.argv[1:5])
here=Path(__file__).resolve().parent
pins={orig:'e7aecb3e7fca8b8ff61105c8205e8cd4ada5269345cda930293bb56c2f9c31ab',dagzip:'fe24247ccb75749dbdc527e2ebd4754830d14973b3b9f1a097316738dae96b07',evidence:'64fedabd36242c96ae201b99bea333fda40fdd782f0f70c526bfed9913474a24'}
sha=lambda b:hashlib.sha256(b).hexdigest()
for f,d in pins.items(): assert sha(f.read_bytes())==d
assert not out.exists()
out.mkdir(parents=True)
with zipfile.ZipFile(orig) as z:
    p='cp433-clean-source/'
    for n in z.namelist():
        if not n.startswith(p) or n.endswith('/'):continue
        rel=Path(n[len(p):]);assert not rel.is_absolute() and '..' not in rel.parts
        target=out/rel;target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes(z.read(n))
old_targets=(out/'audit-targets.txt').read_text().splitlines()
old_root=(out/'PathUAM.lean').read_text()
old_root_targets=re.findall(r'^#print axioms (\S+)\s*$',old_root,re.M)
assert len(old_targets)==9957 and len(old_root_targets)==9984
old_inventory=sha((out/'verification/original-inventory.json').read_bytes())
shared=set()
allowed={'propext','Classical.choice','Quot.sound'}
axioms=re.compile(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
def unique(z,suffix):
    ns=[n for n in z.namelist() if n.endswith(suffix)];assert len(ns)==1,(suffix,ns)
    return z.read(ns[0])
with zipfile.ZipFile(evidence) as z:
    rows=json.loads(unique(z,'/sector-results.json'))
    manifest=json.loads(unique(z,'/replacement-manifest.json'))
    assert len(rows)==len(manifest['records'])==26 and sum(r['count'] for r in rows)==367
    bymodule={r['module']:r for r in rows}
    for r in manifest['records']:
        n=r['file'];m=Path(n).stem;result=bymodule[m]
        assert result['status']=='accepted' and result['count']==r['keys']
        old=out/'PathUAM'/n
        assert sha(old.read_bytes())==r['original_sha256']
        new=unique(z,'/cp456-replacements/PathUAM/'+n)
        assert sha(new)==r['candidate_sha256']
        assert sha(unique(z,'/replacement-build/PathUAM/'+m+'.olean'))==result['olean_sha256']
        reports=axioms.findall(unique(z,'/cp456/'+m+'.log').decode())
        assert len(reports)==r['keys']+1 and all({a.strip() for a in ax.split(',') if a.strip()}<=allowed for _,ax in reports)
        old.write_bytes(new)
    shared={Path(n).stem for n in z.namelist() if '/prototype-build/' in n and n.endswith('.olean')}
    assert len(shared)==26
    for log,expected in [('support.log',27),('final.log',1),('coeffkey.log',2)]:
        reports=axioms.findall(unique(z,'/cp456/'+log).decode())
        assert len(reports)==expected and all({a.strip() for a in ax.split(',') if a.strip()}<=allowed for _,ax in reports)
with zipfile.ZipFile(dagzip) as z:dag=unique(z,'/dag.json')
temp=out/'verification/cp459-generated'
temp.mkdir()
dagpath=temp/'dag.json';dagpath.write_bytes(dag)
# Exact original generators. cp453_roots needs original Coeff source, so
# invoke on a separate extraction of the frozen original, not optimized files.
with zipfile.ZipFile(orig) as z:
    base=temp/'original'
    for n in z.namelist():
        if n.startswith('cp433-clean-source/PathUAM/') and n.endswith('.lean'):
            target=base/'PathUAM'/Path(n).name;target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes(z.read(n))
generated={'CP443Data','CP445Meta','CP453RootData'}
subprocess.run([sys.executable,str(here/'cp443_emit_data.py'),str(dagpath),str(temp/'CP443Data.lean')],check=True)
subprocess.run([sys.executable,str(here/'cp445_emit_meta.py'),str(dagpath),str(temp/'CP445Meta.lean')],check=True)
# The root inventory generator also needs the original integer definitions.
subprocess.run([sys.executable,str(here/'cp453_roots.py'),str(base),str(dagpath),str(temp/'CP453RootData.lean'),str(temp/'original-coefficients.json')],check=True)
new_targets=[]
rewrite=lambda s:re.sub(r'^import (CP\d+\w*)[ \t]*$',lambda m:'import PathUAM.'+m.group(1) if m.group(1) in shared else m.group(0),s,flags=re.M)
for n in sorted(shared):
    source=(temp if n in generated else here)/(n+'.lean')
    assert source.is_file(),n
    s=source.read_text()
    reports=re.findall(r'^#print axioms (\S+)\s*$',s,re.M)
    # All new modules must have audited named targets, even if no original
    # public interface depended on their own named theorems.
    assert reports,(n,'missing named targets')
    new_targets.extend(n+' '+t for t in reports)
    (out/'PathUAM'/(n+'.lean')).write_text(rewrite(s))
for row in manifest['records']:
    f=out/'PathUAM'/row['file']
    f.write_text(rewrite(f.read_text()))
new_names=[x.split()[1] for x in new_targets]
assert len(new_names)==len(set(new_names)) and not set(new_names)&set(old_root_targets)
(out/'audit-targets.txt').write_text('\n'.join(old_targets+new_targets)+'\n')
(out/'PathUAM.lean').write_text(''.join('import PathUAM.'+n+'\n' for n in sorted(shared))+old_root+'\n'+''.join('#print axioms '+t+'\n' for t in new_names))
shutil.rmtree(temp)
assert sha((out/'verification/original-inventory.json').read_bytes())==old_inventory
sources={p.stem:p for p in (out/'PathUAM').glob('*.lean')}
assert len(sources)==1235
deps={n:set(re.findall(r'^import PathUAM\.(\w+)\s*$',p.read_text(),re.M)) for n,p in sources.items()}
assert all(d<=set(sources) for d in deps.values())
assert all(not re.search(r'^import CP\d+',p.read_text(),re.M) for p in sources.values())
assert set(re.findall(r'^import PathUAM\.(\w+)\s*$',(out/'PathUAM.lean').read_text(),re.M))==set(sources)
assert {x.split()[0] for x in old_targets+new_targets}==set(sources)
pending=set(sources);order=[]
while pending:
    ready=sorted(n for n in pending if not deps[n]&pending)
    assert ready
    order.extend(ready);pending-=set(ready)
assert not list(out.rglob('*.olean'))
# SHA256SUMS from original no longer describes the changed source; keep it
# explicitly as historical evidence and produce a fresh separate inventory.
if (out/'SHA256SUMS').exists(): (out/'SHA256SUMS').rename(out/'verification/cp459-original-SHA256SUMS')
report={'status':'source assembly only; changed import paths not yet compiled; original proof production unchanged',
        'original_inventory_sha256':old_inventory,'original_modules':1209,'new_shared_modules':26,
        'optimized_modules':len(sources),'original_module_targets':9957,'added_shared_targets':len(new_targets),
        'optimized_module_targets':len(old_targets+new_targets),'original_root_targets':9984,
        'optimized_root_targets':len(old_root_targets)+len(new_names),
        'original_lean_lines':sum(len(x.splitlines()) for x in []),
        'optimized_lean_lines':sum(len(p.read_bytes().splitlines()) for p in sources.values())+len((out/'PathUAM.lean').read_bytes().splitlines()),
        'shared_lean_lines':sum(len(sources[n].read_bytes().splitlines()) for n in shared),
        'topological_order':order,'replacement_manifest':manifest}
report['original_lean_lines']=447730
(out/'verification/cp459-assembly.json').write_text(json.dumps(report,indent=2)+'\n')
(out/'SHA256SUMS').write_text(''.join(sha(p.read_bytes())+'  '+str(p.relative_to(out))+'\n' for p in sorted(out.rglob('*')) if p.is_file() and p.name!='SHA256SUMS'))
print('CP459 SOURCE ASSEMBLED',json.dumps({k:v for k,v in report.items() if k not in ('topological_order','replacement_manifest')}))
,lambda m:'import PathUAM.'+m.group(1) if m.group(1) in shared else m.group(0),s,flags=re.M)
for n in sorted(shared):
    source=(temp if n in generated else here)/(n+'.lean')
    assert source.is_file(),n
    s=source.read_text()
    reports=re.findall(r'^#print axioms (\S+)\s*$',s,re.M)
    # All new modules must have audited named targets, even if no original
    # public interface depended on their own named theorems.
    assert reports,(n,'missing named targets')
    new_targets.extend(n+' '+t for t in reports)
    (out/'PathUAM'/(n+'.lean')).write_text(rewrite(s))
for row in manifest['records']:
    f=out/'PathUAM'/row['file']
    f.write_text(rewrite(f.read_text()))
new_names=[x.split()[1] for x in new_targets]
assert len(new_names)==len(set(new_names)) and not set(new_names)&set(old_root_targets)
(out/'audit-targets.txt').write_text('\n'.join(old_targets+new_targets)+'\n')
(out/'PathUAM.lean').write_text(''.join('import PathUAM.'+n+'\n' for n in sorted(shared))+old_root+'\n'+''.join('#print axioms '+t+'\n' for t in new_names))
shutil.rmtree(temp)
assert sha((out/'verification/original-inventory.json').read_bytes())==old_inventory
sources={p.stem:p for p in (out/'PathUAM').glob('*.lean')}
assert len(sources)==1235
deps={n:set(re.findall(r'^import PathUAM\.(\w+)\s*$',p.read_text(),re.M)) for n,p in sources.items()}
assert all(d<=set(sources) for d in deps.values())
assert all(not re.search(r'^import CP\d+',p.read_text(),re.M) for p in sources.values())
assert set(re.findall(r'^import PathUAM\.(\w+)\s*$',(out/'PathUAM.lean').read_text(),re.M))==set(sources)
assert {x.split()[0] for x in old_targets+new_targets}==set(sources)
pending=set(sources);order=[]
while pending:
    ready=sorted(n for n in pending if not deps[n]&pending)
    assert ready
    order.extend(ready);pending-=set(ready)
assert not list(out.rglob('*.olean'))
# SHA256SUMS from original no longer describes the changed source; keep it
# explicitly as historical evidence and produce a fresh separate inventory.
if (out/'SHA256SUMS').exists(): (out/'SHA256SUMS').rename(out/'verification/cp459-original-SHA256SUMS')
report={'status':'source assembly only; changed import paths not yet compiled; original proof production unchanged',
        'original_inventory_sha256':old_inventory,'original_modules':1209,'new_shared_modules':26,
        'optimized_modules':len(sources),'original_module_targets':9957,'added_shared_targets':len(new_targets),
        'optimized_module_targets':len(old_targets+new_targets),'original_root_targets':9984,
        'optimized_root_targets':len(old_root_targets)+len(new_names),
        'original_lean_lines':sum(len(x.splitlines()) for x in []),
        'optimized_lean_lines':sum(len(p.read_bytes().splitlines()) for p in sources.values())+len((out/'PathUAM.lean').read_bytes().splitlines()),
        'shared_lean_lines':sum(len(sources[n].read_bytes().splitlines()) for n in shared),
        'topological_order':order,'replacement_manifest':manifest}
report['original_lean_lines']=447730
(out/'verification/cp459-assembly.json').write_text(json.dumps(report,indent=2)+'\n')
(out/'SHA256SUMS').write_text(''.join(sha(p.read_bytes())+'  '+str(p.relative_to(out))+'\n' for p in sorted(out.rglob('*')) if p.is_file() and p.name!='SHA256SUMS'))
print('CP459 SOURCE ASSEMBLED',json.dumps({k:v for k,v in report.items() if k not in ('topological_order','replacement_manifest')}))
