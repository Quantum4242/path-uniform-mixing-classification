"""CP489 recover the final failure archive's 1207 fresh objects after strict audit,
then repair only the two proof bodies. No re-use of the failed module."""
import hashlib,json,importlib.util,re,sys,zipfile
from pathlib import Path
from cp434 import workspace,digest,extract
w=Path(sys.argv[1]);archive=Path(sys.argv[2]);sp='PathUAM/PathEvenOriginCount.lean'
old='947406273abb6efeadb13d722cd1d3c53b0c105631bf69536d4cb3ea67b1839a'
new='49b55b07a24e14488d8a590cfa9894a2347a6386753776a486e1dc57d04fc491'
assert digest(archive)=='05a08949210b7d1908a895f47c59fd425f4ad947ce207eb84c9f05bc8f9e3746'
assert not (w/'fresh-certification').exists() and not (w/'audit').exists()
stage=w.parent/'cp489-failure-extract'
extract(archive,stage,{'lean-ci-evidence','original-workspace'})
p=stage/'original-workspace';s=json.loads((p/'fresh-certification/state.json').read_text())
L=json.loads((p/'audit/certification-ledger.json').read_text())
assert s['identity']['lineage']=='49367255841-1-cp488-proof-repair'
assert s['identity']['verifier_sha256']==digest(w/'verification/certify.py')
assert re.search(r'4\.36\.0,.*611c117b',s['identity']['lean_version'])
assert L['lean_version']==s['identity']['lean_version'] and L['sources_unchanged'] and not L['complete'] and L['mode']=='all'
assert L['module_count']==1209 and L['module_target_count']==9957 and L['root_target_count']==9984
assert digest(p/sp)==old
(w/sp).write_bytes((p/sp).read_bytes())
src,tracked,deps,targets=workspace(w)
assert tracked==L['source_sha256']==s['identity']['sources']
assert len(s['status'])==1182 and len(s['files'])==3547
assert all(digest(p/n)==h for n,h in s['files'].items() if n!='audit/status.json')
assert json.loads((p/'audit/status.json').read_text())==L['modules']
passed={n:v for n,v in L['modules'].items() if v['status']=='passed'}
assert len(passed)==1207 and sum(v['audited'] for v in passed.values())==9934
assert set(L['modules'])==set(src)
assert {n:v['status'] for n,v in L['modules'].items() if n not in passed}=={'PathEvenOriginCount':'failed','PathEvenPatternCount':'blocked'}
assert all(passed[n]==v for n,v in s['status'].items())
assert set(L['aggregate']['dependencies'])=={'PathEvenOriginCount','PathEvenPatternCount'}
assert {q.stem for q in (p/'fresh-certification/build/PathUAM').glob('*.olean')}==set(passed)
assert {q.name for q in (p/'fresh-certification/build/PathUAM').iterdir()}=={n+'.olean' for n in passed}
spec=importlib.util.spec_from_file_location('verifier',w/'verification/certify.py');ver=importlib.util.module_from_spec(spec);spec.loader.exec_module(ver)
for n,v in passed.items():
    assert deps[n]<=passed.keys() and v['exit']==0 and not v['rejected'] and v['source_sha256']==tracked['PathUAM/'+n+'.lean']
    rr=(p/'audit'/(n+'.raw.txt')).read_text()
    got,bad=ver.audit(rr.splitlines())
    assert not bad and 'sorryAx' not in rr and 'declaration uses' not in rr and sorted(got)==sorted(targets[n])==v['accepted_targets']
    assert v['audited']==v['expected']==len(got)
    log=(p/'audit'/(n+'.log')).read_text()
    assert 'sha256='+v['source_sha256']+'\n' in log and log.endswith(f'exit=0 audited={len(got)} expected={len(got)} passed=True\n')
# Reconstruct from the exact pinned CI failure artifact; old state is verified above.
# The final ledger identifies the 25 additional objects which were compiled in the same job.
a="  exact ⟨Finset.card_pos.mpr ⟨i,by simp [CentralMixed.active,hi]⟩,\n    Finset.card_pos.mpr ⟨j,by simp [CentralMixed.active,hj]⟩⟩"
b="""  refine ⟨Finset.card_pos.mpr ⟨i, ?_⟩, Finset.card_pos.mpr ⟨j, ?_⟩⟩
  · change i ∈ Finset.univ.filter (fun k => a k ≠ 0)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  · change j ∈ Finset.univ.filter (fun k => b k ≠ 0)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩"""
c="  rw [hDa i j,hGa i j,congrFun ea i,congrFun eb j]"
d="""  calc
    D i j = D i 0 + D 0 j := hDa i j
    _ = G i 0 + G 0 j := congrArg₂ (· + ·) (congrFun ea i) (congrFun eb j)
    _ = G i j := (hGa i j).symm"""
raw=(w/sp).read_text();assert raw.count(a)==raw.count(c)==1
(w/sp).write_text(raw.replace(a,b).replace(c,d));assert digest(w/sp)==new
_,tracked2,deps2,targets2=workspace(w)
assert tracked2==dict(tracked,**{sp:new}) and deps2==deps and targets2==targets
assert all(deps[n]<=passed.keys() for n in passed)
for f in ['PathEvenOriginCount.log','PathEvenOriginCount.raw.txt','certification-ledger.json']:
    (p/'audit'/f).unlink()
(p/'audit/status.json').write_text(json.dumps(passed,indent=2))
assert {q.name for q in (p/'audit').iterdir()}=={'status.json'}|{n+ext for n in passed for ext in ('.log','.raw.txt')}
(p/'audit').rename(w/'audit');(p/'fresh-certification').rename(w/'fresh-certification')
manifest=w/'SHA256SUMS';text=manifest.read_text()
original='b7c66cc1b92f820677d84fb2a5af0c85b78684787ce90550acab1f74daf84f6e'
assert text.count(original+'  '+sp)==1
manifest.write_text(text.replace(original+'  '+sp,new+'  '+sp))
s['identity']['sources']=tracked2;s['identity']['lineage']='49367255841-1-cp489-proof-repair'
s['status']=passed;s['files']={str(q.relative_to(w)):digest(q) for dd in ('fresh-certification/build','audit') for q in sorted((w/dd).rglob('*')) if q.is_file()}
(w/'fresh-certification/state.json').write_text(json.dumps(s,sort_keys=True))
assert len(s['files'])==3622
report={'source_archive_sha256':digest(archive),'recovered_modules':1207,'recovered_targets':9934,'previous_checkpoint_modules':1182,'additional_objects':25,'new_lineage':s['identity']['lineage'],'changed_path':sp,'old_sha256':old,'new_sha256':new,'pending':sorted(set(src)-set(passed)),'proof_body_only':True}
Path('lean-ci-evidence/cp489-recovery.json').write_text(json.dumps(report,indent=2)+'\n')
print('CP489 SAFE RECOVERY',json.dumps(report),flush=True)
