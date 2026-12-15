"""Recover exact successful proof blocks from CP469's failed final bridge.
Split the reusable generic proof library so its future consumers do not rebuild it.
No change to any mathematical statement or previously accepted proof body.
"""
import hashlib,json,re,sys,zipfile
from pathlib import Path
p,out=map(Path,sys.argv[1:3])
assert hashlib.sha256(p.read_bytes()).hexdigest()=='8d8ee0ef37b33cfe1fde8013dc2b56b5ec9f598f557b60bab3368cc30dde0465'
with zipfile.ZipFile(p) as z:
    s=z.read('CP469Reflection.lean').decode()
    names=json.loads(z.read('targets.json'))
    log=z.read('Reflection.log').decode()
    assert 'Tactic `rewrite` failed' in log
    reports=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log)
    good={n for n,a in reports if {x.strip() for x in a.split(',') if x.strip()}<={'propext','Classical.choice','Quot.sound'}}
    assert set(names[:-1])==good and len(names)==15
assert s.count('end CP469\n')==1
pre,rest=s.split('end CP469\n',1)
core=pre+'end CP469\n'
core_names=names[:9];sector_names=names[9:]
assert all(n.startswith('CP469.') for n in core_names)
assert len(sector_names)==6
imports=''.join(line+'\n' for line in pre.splitlines() if line.startswith('import '))
assert imports
old='  intro j\n  have h := CP469.certificate'
new='  intro j\n  change Fin 32 at j\n  have h := CP469.certificate'
assert rest.count(old)==1
rest=rest.replace(old,new)
old='  rw [cp469_lhs,cp469_col,cp469_cyc,cp469_quo] at h'
new='  rw [cp469_lhs j,cp469_col j,cp469_cyc,cp469_quo j] at h'
assert rest.count(old)==1
rest=rest.replace(old,new)
rest='\n'.join(line for line in rest.splitlines() if not line.startswith('#print axioms CP469.'))+'\n'
out.mkdir(parents=True,exist_ok=True)
(out/'CP470Core.lean').write_text(core+''.join('#print axioms '+n+'\n' for n in core_names))
(out/'CP470Sector.lean').write_text(imports+'import CP470Core\n'+rest)
(out/'targets.json').write_text(json.dumps({'Core':core_names,'Sector':sector_names},indent=2)+'\n')
print('CP470 RECOVERED',len(core_names),len(sector_names),'unchanged declarations; repaired final rewrite only')
