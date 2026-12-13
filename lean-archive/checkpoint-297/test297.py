from pathlib import Path
import subprocess,sys,re,tempfile,hashlib
from collections import Counter
here=Path(__file__).resolve().parent
rows=[([1,1],-10666443520),([2],-9879804066),([1],0),([],151324086900),([1,1,1,1,1],0),([1,1,1,1,3],0),([2,2,2,2],40645080),([1,1,1,1,2],-976853520),([1,1,1,1],3616660440),([1,1,1,2],0),([1,1,1,2,2],0),([1,1,1],0),([1,1,2,2,2],81290160)]
vec=lambda p:'!['+','.join(map(str,[5-len(p)]+[p.count(k) for k in range(1,9)]))+']'
head='import PathUAM.PathEvenFiniteLookup\nimport PathUAM.PathEvenFinitePilot\n\nnoncomputable section\nopen scoped BigOperators\nnamespace PathUAM.EvenFiniteInteger.Certificates\nopen EvenSectorFourier EvenGlobalCover EvenParity\n\nnamespace q20_b0\n\n'
end='\nend q20_b0\nend PathUAM.EvenFiniteInteger.Certificates\n'
base=head+'def keys : Finset Key := {\n  '+',\n  '.join(vec(p) for p,v in rows)+'}\n\ndef lookup (k : Key) : ℤ :=\n'+''.join(f'  if k = {vec(p)} then {v} else\n' for p,v in rows)+'  0\n'+end
stmt='set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem checked_coefficients : ∀ k∈keys,lookup k=iNumerator 5 false 8 (liftKey k) := by\n'
audit='#print axioms PathUAM.EvenFiniteInteger.Certificates.q20_b0.checked_coefficients\n'
coeff=head.replace('import PathUAM.PathEvenFinitePilot','import PathUAM.PathEvenFinitePilot\nimport PathUAM.PathEvenFiniteGapQ20B0Base')+stmt+'  decide +kernel\n'+end+audit
with tempfile.TemporaryDirectory() as td:
 d=Path(td)/'PathUAM';d.mkdir();b=d/'PathEvenFiniteGapQ20B0Base.lean';p=d/'PathEvenFiniteGapQ20B0Coeff.lean'
 b.write_text(base);p.write_text(coeff)
 r=subprocess.run([sys.executable,str(here/'dag297coeff.py'),td],capture_output=False,text=True,check=True)
 t=p.read_text();assert stmt in t and t.count(audit)==1 and b.read_text()==base
 names=re.findall(r'^private theorem (cp294Read\d+) ',t,re.M);assert len(names)==len(set(names))
 assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',t,re.M)
 print('Generated states',len(names),'pruned',t.count('  apply cp296_read_outside'),'bytes',len(t.encode()),'lines',len(t.splitlines()))
 print('SHA256',hashlib.sha256(t.encode()).hexdigest())
 (here/'generated.lean').write_text(t)
 # Corrupt one coefficient: generator must stop without replacing file.
 b.write_text(base.replace('-10666443520','-10666443521',1));p.write_text(coeff)
 r=subprocess.run([sys.executable,str(here/'dag297coeff.py'),td],capture_output=True,text=True);assert r.returncode and p.read_text()==coeff
 print('Corrupted coefficient rejected; input unchanged')
