"""CP492 restore the 1208 verified objects from pinned failed CP489 archive.
Only PathEvenPatternCount and the root remain."""
import json,importlib.util,re,sys
from pathlib import Path
from cp434 import workspace,digest,extract
OLD='2ffca98eb1b806886dd2c5724aa5715dc860acb3531baf4682c6a74886230958'
NEW='4cce8b55d979c494853b713455f81b616ffc36302fd4a5527761e20699a88b55'
ORIGINAL='c82373c621e94a65edc4af38b3106dc917e104c90f653a4f46b000a3f231b699'
def patch(raw):
    old="-- A lifted proposition is a subsingleton; embed it into the singleton type.\nlocal instance (p : Prop) : Fintype (PLift p) := by\n  letI : Finite (PLift p) :=\n    Finite.of_injective (fun _ : PLift p => ()) (fun a b _ => by cases a; cases b; rfl)\n  exact Fintype.ofFinite _\n\n"
    replacement="  deriving DecidableEq\n\n-- Explicit finite encoding: discard only proof-irrelevant equality fields.\nprivate def patternKey {r s : ℕ} : Pattern r s → (Fin 2 × AxisChoices r 2 × AxisChoices s 4) ⊕ (Fin 2 × AxisChoices r 2 × AxisChoices s 5) ⊕ (Fin 2 × AxisChoices r 2 × AxisChoices s 6) ⊕ (Fin 2 × AxisChoices r 2 × AxisChoices s 8) ⊕ (Fin 2 × AxisChoices r 3 × AxisChoices s 5) ⊕ (Fin 2 × AxisChoices r 3 × AxisChoices s 6)\n  | .row25_24 _ _ σ I J => Sum.inl (σ, I, J)\n  | .row25_25 _ _ σ I J => Sum.inr (Sum.inl (σ, I, J))\n  | .row26_26 _ _ σ I J => Sum.inr (Sum.inr (Sum.inl (σ, I, J)))\n  | .row28_28 _ _ σ I J => Sum.inr (Sum.inr (Sum.inr (Sum.inl (σ, I, J))))\n  | .row35_35 _ _ σ I J => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (σ, I, J)))))\n  | .row36_36 _ _ σ I J => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ((σ, I, J))))))\n\nnoncomputable instance instFintypePattern (r s : ℕ) : Fintype (Pattern r s) := by\n  classical\n  letI : Finite (Pattern r s) := Finite.of_injective (@patternKey r s) (by\n    intro a b h\n    cases a <;> cases b <;> simp_all [patternKey] <;> aesop)\n  exact Fintype.ofFinite _"
    assert raw.count(old)==1 and raw.count('  deriving Fintype, DecidableEq')==1
    return raw.replace(old,'').replace('  deriving Fintype, DecidableEq',replacement)
w=Path(sys.argv[1]);archive=Path(sys.argv[2]);sp='PathUAM/PathEvenPatternCount.lean';origin='PathUAM/PathEvenOriginCount.lean'
old_origin='b7c66cc1b92f820677d84fb2a5af0c85b78684787ce90550acab1f74daf84f6e'
new_origin='49b55b07a24e14488d8a590cfa9894a2347a6386753776a486e1dc57d04fc491'
assert digest(archive)=='420adb2a3413884bd03b2bc2cc91e334538917c66b49d4c12e3ac6e83f16bc88'
assert not (w/'fresh-certification').exists() and not (w/'audit').exists()
stage=w.parent/'cp492-failure-extract';extract(archive,stage,{'lean-ci-evidence','original-workspace'})
p=stage/'original-workspace'
s=json.loads((p/'fresh-certification/state.json').read_text())
L=json.loads((p/'audit/certification-ledger.json').read_text())
assert s['identity']['lineage']=='49367255841-1-cp491-plift-finite'
assert s['identity']['verifier_sha256']==digest(w/'verification/certify.py')
assert re.search(r'4\.36\.0,.*611c117b',s['identity']['lean_version'])
assert L['lean_version']==s['identity']['lean_version'] and L['sources_unchanged'] and not L['complete'] and L['mode']=='all'
assert L['module_count']==1209 and L['module_target_count']==9957 and L['root_target_count']==9984
assert digest(p/origin)==new_origin and digest(w/origin)==old_origin
(w/origin).write_bytes((p/origin).read_bytes())
assert digest(w/sp)==ORIGINAL and digest(p/sp)==OLD
(w/sp).write_bytes((p/sp).read_bytes())
src,tracked,deps,targets=workspace(w)
assert tracked==L['source_sha256']==s['identity']['sources'] and digest(w/sp)==OLD
assert len(s['status'])==1208 and len(s['files'])==3625
assert all(digest(p/n)==h for n,h in s['files'].items() if n!='audit/status.json')
assert json.loads((p/'audit/status.json').read_text())==L['modules']
passed={n:v for n,v in L['modules'].items() if v['status']=='passed'}
assert len(passed)==1208 and sum(v['audited'] for v in passed.values())==9941
assert set(L['modules'])==set(src)
assert {n:v['status'] for n,v in L['modules'].items() if n not in passed}=={'PathEvenPatternCount':'failed'}
assert passed==s['status']
assert set(L['aggregate']['dependencies'])=={'PathEvenPatternCount'}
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
(w/sp).write_text(patch((w/sp).read_text()))
assert digest(w/sp)==NEW
_,tracked2,deps2,targets2=workspace(w)
assert tracked2==dict(tracked,**{sp:NEW}) and deps2==deps and targets2==targets
assert all(deps[n]<=passed.keys() for n in passed)
for f in ['PathEvenPatternCount.log','PathEvenPatternCount.raw.txt','certification-ledger.json']:(p/'audit'/f).unlink()
(p/'audit/status.json').write_text(json.dumps(passed,indent=2))
assert {q.name for q in (p/'audit').iterdir()}=={'status.json'}|{n+ext for n in passed for ext in ('.log','.raw.txt')}
(p/'audit').rename(w/'audit');(p/'fresh-certification').rename(w/'fresh-certification')
manifest=w/'SHA256SUMS';text=manifest.read_text()
for path,a,b in [(origin,old_origin,new_origin),(sp,ORIGINAL,NEW)]:
    assert text.count(a+'  '+path)==1
    text=text.replace(a+'  '+path,b+'  '+path)
manifest.write_text(text)
s['identity']['sources']=tracked2;s['identity']['lineage']='49367255841-1-cp492-explicit-finite'
s['status']=passed;s['files']={str(q.relative_to(w)):digest(q) for dd in ('fresh-certification/build','audit') for q in sorted((w/dd).rglob('*')) if q.is_file()}
(w/'fresh-certification/state.json').write_text(json.dumps(s,sort_keys=True))
assert len(s['files'])==3625
report={'source_archive_sha256':digest(archive),'recovered_modules':1208,'recovered_targets':9941,'new_lineage':s['identity']['lineage'],'changed_path':sp,'old_sha256':OLD,'new_sha256':NEW,'pending':sorted(set(src)-set(passed)),'cardinality_bound_unchanged':20,'instance_elaboration_repair':True}
Path('lean-ci-evidence/cp492-recovery.json').write_text(json.dumps(report,indent=2)+'\n')
print('CP492 SAFE RECOVERY',json.dumps(report),flush=True)
