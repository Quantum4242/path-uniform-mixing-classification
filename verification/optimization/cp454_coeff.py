"""Generate isolated exact-type coefficient proof candidates, without importing
the frozen Coeff modules or replacing their source. Input inventory is tied
to the original CP433 snapshot and CP442 root mapping."""
import json,re,sys,hashlib
from pathlib import Path
src,inventory,out=map(Path,sys.argv[1:4])
d=json.loads(inventory.read_text())['records']
bykey={(a['source'],tuple(a['key'])):a for a in d if 'key' in a}
assert len(bykey)==367
pat=re.compile(r'private theorem (cp294Key\d+)\s*:\s*lookup\s*(!\[[^\]]+\])\s*=\s*iNumerator\s+(\d+)\s+(true|false)\s+8\s+\(liftKey\s+(!\[[^\]]+\])\)\s*:= by')
report=[]
out.mkdir(exist_ok=True)
for f in sorted((src/'PathUAM').glob('PathEvenFiniteGapQ*Coeff.lean')):
    t=f.read_text()
    m=re.fullmatch(r'PathEvenFiniteGapQ(\d+)B([01])Coeff',f.stem); assert m
    q,b=map(int,m.groups())
    mod=f'CP454Q{q}B{b}'
    base=f.stem.removesuffix('Coeff')+'Base'
    ns=f'q{q}_b{b}'
    matches=list(pat.finditer(t))
    assert len(matches)==len(re.findall(r'^\s*private theorem cp294Key\d+\b',t,re.M))
    heads=[a['original_key_theorem_headers'] for a in d if a['source']==f.name and 'original_key_theorem_headers' in a]
    assert len(heads)==1 and len(heads[0])==len(matches)
    lines=[f'import PathUAM.{base}','import CP454Key','import CP453Support',
      'noncomputable section','open scoped BigOperators',
      'namespace PathUAM.EvenFiniteInteger.Certificates',
      'open EvenSectorFourier EvenGlobalCover EvenParity',
      f'namespace {ns}','set_option maxRecDepth 100000','set_option maxHeartbeats 0']
    names=[]
    for ix,m in enumerate(matches):
        name,k,n,bias,k2=m.groups(); assert k==k2 and (bias=='true')==bool(b)
        key=tuple(map(int,k[2:-1].split(',')))
        rec=bykey[(f.name,key)]
        assert rec['n']==int(n) and rec['b']==b and sum(key)==int(n)
        start=rec['root_start']
        head=m.group().removesuffix(':= by').strip()
        assert head==heads[0][ix].strip()
        names.append(name)
        lines.extend([head+' := by','  symm',
          f'  apply CP454Key.numerator_eq {n} {bias} {k} {start} (lookup {k}) CP453Support.all_supported',
          '  · decide +kernel','  · decide +kernel','  · decide +kernel',''])
    lines += [f'#print axioms {name}' for name in names]
    lines += [f'end {ns}','end PathUAM.EvenFiniteInteger.Certificates']
    path=out/(mod+'.lean'); path.write_text('\n'.join(lines)+'\n')
    report.append({'module':mod,'base':base,'count':len(names),'names':names,'original':f.name,
      'original_sha256':hashlib.sha256(f.read_bytes()).hexdigest(),
      'candidate_sha256':hashlib.sha256(path.read_bytes()).hexdigest()})
assert len(report)==26 and sum(a['count'] for a in report)==367
(out/'manifest.json').write_text(json.dumps(report,indent=2))
print('CP454 EXACT HEADER CANDIDATES',len(report),sum(a['count'] for a in report))
