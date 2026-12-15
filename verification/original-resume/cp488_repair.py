"""CP488: migrate only a verified, closed, unaffected original checkpoint.
Repair two tactic-body introductions; preserve all mathematical statements.
The old and new source hashes are pinned and all other identities stay equal."""
import json,sys
from pathlib import Path
from cp434 import workspace,digest
w=Path(sys.argv[1])
p=w/'PathUAM/PathEvenOriginCount.lean';sp='PathUAM/PathEvenOriginCount.lean'
old='b7c66cc1b92f820677d84fb2a5af0c85b78684787ce90550acab1f74daf84f6e'
new='947406273abb6efeadb13d722cd1d3c53b0c105631bf69536d4cb3ea67b1839a'
state=w/'fresh-certification/state.json';s=json.loads(state.read_text())
src,tracked,deps,targets=workspace(w)
assert len(s['status'])==1158 and s['identity']['sources']==tracked
assert sum(v['audited'] for v in s['status'].values())==9759 and len(s['files'])==3475
assert digest(p)==old and 'PathEvenOriginCount' not in s['status']
assert all(deps[n]<=s['status'].keys() for n in s['status'])
assert {n for n in deps if 'PathEvenOriginCount' in deps[n]}=={'PathEvenPatternCount'}
assert all('PathEvenOriginCount' not in deps[n] for n in s['status'])
assert all(digest(w/n)==h for n,h in s['files'].items())
a="  let D := fun i j => B (ResidueCoordinates.index (2*r+1) (2*s+1) (i,j))\n  intro h00 hadd hr hs'\n"
b="  intro D h00 hadd hr hs'\n"
c="""  let D := fun i j => coeff m c g ((2*r+1)*(2*s+1)) 0 hn hg
      (ResidueCoordinates.index (2*r+1) (2*s+1) (i,j))
  let G := fun i j => coeff m e g ((2*r+1)*(2*s+1)) 0 hn hg
      (ResidueCoordinates.index (2*r+1) (2*s+1) (i,j))
  intro hA hB
"""
d="  intro D G hA hB\n"
raw=p.read_text();assert raw.count(a)==raw.count(c)==1
p.write_text(raw.replace(a,b).replace(c,d));assert digest(p)==new
src2,tracked2,deps2,targets2=workspace(w)
assert deps2==deps and targets2==targets and tracked2==dict(tracked,**{sp:new})
s['identity']['sources']=tracked2
s['identity']['lineage']='49367255841-1-cp488-proof-repair'
tmp=state.with_suffix('.tmp');tmp.write_text(json.dumps(s,sort_keys=True));tmp.replace(state)
manifest=w/'SHA256SUMS';m=manifest.read_text()
assert m.count(old+'  '+sp)==1
manifest.write_text(m.replace(old+'  '+sp,new+'  '+sp))
report={'old_lineage':'49367255841-1','new_lineage':s['identity']['lineage'],'changed_path':sp,'old_sha256':old,'new_sha256':new,'retained_modules':1158,'retained_targets':9759,'remaining_modules':sorted(set(src)-set(s['status'])),'affected_modules':['PathEvenOriginCount','PathEvenPatternCount'],'source_changes_only':[sp],'theorem_statements_changed':False}
Path('lean-ci-evidence/cp488-repair.json').write_text(json.dumps(report,indent=2)+'\n')
print('CP488 verified safe migration:',json.dumps(report),flush=True)
