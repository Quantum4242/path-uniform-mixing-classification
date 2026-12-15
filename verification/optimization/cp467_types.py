"""Prepare independent type readout from frozen original heads.
No proof holes, axioms, proof recompilation or changes to either project.
Compare elaborated closed Expr trees, ignoring only source metadata.
This is an additional semantic precheck, not the official external comparator.
"""
import collections, hashlib, json, re, shutil, sys, zipfile
from pathlib import Path
old,opt,artifact,out=map(Path,sys.argv[1:5])
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(artifact)=='b430e8d7e78bbe20a45e7a3834c0eb0c6a853ec0ad5deccf5a7cdd2edbf5f089'
state=json.loads((old/'fresh-certification/state.json').read_text())
osrc={p.stem:p for p in (old/'PathUAM').glob('*.lean')}
nsrc={p.stem:p for p in (opt/'PathUAM').glob('*.lean')}
changed={n for n,p in osrc.items() if sha(p)!=sha(nsrc[n])}
shared=set(nsrc)-set(osrc)
assert len(changed)==len(shared)==26
deps=lambda p:set(re.findall(r'^import PathUAM\.(\w+)\s*$',p.read_text(encoding='utf-8-sig'),re.M))
affected=set(changed)
while True:
    more={n for n,p in nsrc.items() if deps(p)&affected}-affected
    if not more:break
    affected|=more
assert len(affected)==70
seed=set(state['status'])-affected
assert all(deps(osrc[n])<=seed and sha(osrc[n])==sha(nsrc[n])==state['status'][n]['source_sha256'] for n in seed)
out.mkdir(parents=True,exist_ok=True)
build=out/'optimized-build'/'PathUAM';build.mkdir(parents=True)
for n in sorted(seed):
    shutil.copy2(old/'fresh-certification/build/PathUAM'/(n+'.olean'),build/(n+'.olean'))
expected=collections.defaultdict(list)
for line in (opt/'audit-targets.txt').read_text().splitlines():
    m,t=line.split();expected[m].append(t)
with zipfile.ZipFile(artifact) as z:
    ledger=json.loads(z.read('integration/integration-status.json'))
    rs=ledger['results'];assert set(rs)==changed|shared
    for n,v in rs.items():
        assert v['status']=='passed' and v['exit']==0 and not v['rejected'] and sha(nsrc[n])==v['source_sha256']
        raw=z.read('integration/'+n+'.raw.txt').decode()
        a=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",raw)
        assert len(a)==len(expected[n]) and sorted(x for x,_ in a)==sorted(expected[n])
        assert all({x.strip() for x in ax.split(',') if x.strip()}<={'propext','Classical.choice','Quot.sound'} for _,ax in a)
        assert 'sorryAx' not in raw and 'declaration uses' not in raw
        b=z.read('integration/integration-build/PathUAM/'+n+'.olean')
        assert hashlib.sha256(b).hexdigest()==v['olean_sha256']
        (build/(n+'.olean')).write_bytes(b)
    assert all(deps(nsrc[n])<=seed|rs.keys() for n in rs)
imports=set();specs=[];targets=[]
for n in sorted(changed):
    s=osrc[n].read_text()
    ds=deps(osrc[n]);assert ds<=seed
    imports|=ds
    ns=re.search(r'^namespace (q\d+_b[01])$',s,re.M).group(1)
    prop=re.search(r'^theorem checked_coefficients\s*:\s*(.*?)\s*:= by',s,re.M|re.S).group(1)
    target='PathUAM.EvenFiniteInteger.Certificates.'+ns+'.checked_coefficients'
    assert expected[n]==[target]
    assert prop==re.search(r'^theorem checked_coefficients\s*:\s*(.*?)\s*:= by',nsrc[n].read_text(),re.M|re.S).group(1)
    specs.append((ns,prop));targets.append(target)
inv=json.loads((old/'verification/original-inventory.json').read_text())
assert len(inv['module_targets'])==8552 and len(inv['root_targets'])==8579
assert set(inv['module_targets'])<=set(t for a in expected.values() for t in a)
assert (old/'verification/original-inventory.json').read_bytes()==(opt/'verification/original-inventory.json').read_bytes()
common=(Path(__file__).resolve().parent/'CP467ExprReadout.lean').read_text()
prefix=lambda modules:'import Lean\n'+''.join('import PathUAM.'+n+'\n' for n in sorted(modules))+'\n'+common+'\n'
trusted=prefix(imports)+'\nnoncomputable section\nopen scoped BigOperators\nnamespace PathUAM.EvenFiniteInteger.Certificates\nopen EvenSectorFourier EvenGlobalCover EvenParity\n'
for ns,prop in specs:
    trusted+=f'namespace {ns}\ndef cp467Expected : Prop := {prop}\nend {ns}\n'
trusted+='end PathUAM.EvenFiniteInteger.Certificates\n'
candidate=prefix(changed)
for target in targets:
    expectedName=target.rsplit('.',1)[0]+'.cp467Expected'
    trusted+=f'run_cmd CP467Readout.expected `{expectedName} "{target}"\n'
    candidate+=f'run_cmd CP467Readout.actual `{target}\n'
(out/'CP467Trusted.lean').write_text(trusted);(out/'CP467Actual.lean').write_text(candidate)
(out/'targets.json').write_text(json.dumps(targets,indent=2)+'\n')
print('CP467 PREFLIGHT',len(seed),len(rs),len(targets),'separate expected/actual environments')
