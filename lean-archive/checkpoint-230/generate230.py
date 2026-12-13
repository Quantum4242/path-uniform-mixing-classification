#!/usr/bin/env python3
"""CP230 concrete finite-gap certificates and final finite-case UAM readout.

Use only the R furnished by the checked physical relation theorem. The
table coefficients are independent integer candidates; coverage, each
coefficient's equality, and positivity are explicit kernel proof goals.
No claim of compilation until the generated modules pass audit.
"""
from pathlib import Path
import json,re,sys
here=Path(__file__).resolve().parent
cases=json.loads((here.parent/'checkpoint-223/finite-reconstruction.json').read_text())['cases']
gaps={(c['q'],c['b']):c for c in json.loads((here.parent/'checkpoint-229/exact-gap-moments.json').read_text())['cases']}
def vec(a):return '!['+','.join(map(str,a))+']'
P='PathUAM.EvenFiniteInteger.Certificates'
def relation_ns(q,b):
    return f'PathUAM.EvenFinitePrune.{"Pilot" if q in (20,28) else "Concrete"}.q{q}_b{b}'
def sector(c):
    q,b,n=c['q'],c['b'],c['n']
    par='true' if c['indices'][0]%2 else 'false'
    bias='true' if b else 'false'
    m=q//2-1;N=q-1
    g=gaps[q,b]; U=int(g['targetU']); name=f'q{q}_b{b}'
    table=[]
    for e in g['coefficients']:
        p=e['pattern'];h=[n-len(p)]+[p.count(k) for k in range(1,9)]
        assert all(k in range(1,9) for k in p) and sum(p)<=8
        assert sum(h)==n
        table.append((vec(h),int(e['value'])))
    assert len({k for k,v in table})==len(table)
    vals='\n'.join(f'  if k = {h} then {v} else' for h,v in table)+'\n  0'
    keys=',\n  '.join(h for h,v in table)
    R=relation_ns(q,b)+'.R'
    src=f'''namespace {name}

def keys : Finset Key := {{
  {keys}}}

def lookup (k : Key) : ℤ :=
{vals}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_coefficients : ∀ k∈keys,lookup k=iNumerator {n} {bias} 8 (liftKey k) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coverage : usedKeys {R} ⊆ keys := by
  decide +kernel

theorem valid : TableValid {bias} {R} lookup := by
  intro k hk
  exact checked_coefficients k (coverage hk)

theorem target_checked : ({U}:ℝ)=EvenBudget.den ({n}:ℝ)*EvenBudget.U {bias} {n} := by
  norm_num [EvenBudget.den,EvenBudget.U,EvenBudget.uNum,EvenBudget.bias]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem positive_integer : 0<fastGap {bias} {N} ({U}) {R} lookup := by
  decide +kernel

theorem positive_gap :
    0<finiteGap (sectorBias {m} {par}) (2*({m}:ℝ)+1) {R} := by
  have h := finiteGap_of_table {bias} {N} ({U}) {R} lookup
    (by decide) (by decide) target_checked valid positive_integer
  simpa [sectorBias] using h

end {name}

'''
    return src,[f'{P}.{name}.{t}' for t in ['checked_coefficients','coverage','valid','target_checked','positive_integer','positive_gap']]
def module(group,idx):
    qs=sorted({c['q'] for c in group})
    s='import PathUAM.PathEvenFiniteLookup\n'
    if idx==0:s+='import PathUAM.PathEvenFinitePilot\n'
    else:s+=f'import PathUAM.PathEvenFiniteCases{idx}\n'
    s+=f'\nnoncomputable section\nopen scoped BigOperators\nnamespace {P}\nopen EvenSectorFourier EvenGlobalCover EvenParity\n\n'
    ts=[]
    for c in group:
        src,t=sector(c);s+=src;ts+=t
    for q in qs:
        m=q//2-1
        cs=[c for c in group if c['q']==q];assert len(cs)==2
        bypar={str(bool(c['indices'][0]%2)).lower():c['b'] for c in cs}
        bf,bt=bypar['false'],bypar['true'];rf=relation_ns(q,bf);rt=relation_ns(q,bt)
        s+=f'''namespace q{q}
def R : (s : Bool) → Finset (Fin (sectorSize {m} s) → ℤ)
  | false => {rf}.R
  | true => {rt}.R

theorem uniform : Walk.UniformAverageMixing {q-1} := by
  apply uniform_even_of_finite_relations {m} (by decide) (by decide) R
  · intro s u hw
    cases s
    · exact {rf}.complete_list u hw
    · exact {rt}.complete_list u hw
  · intro s
    cases s
    · exact q{q}_b{bf}.positive_gap
    · exact q{q}_b{bt}.positive_gap

end q{q}

'''
        ts.append(f'{P}.q{q}.uniform')
    s+=f'end {P}\n'+''.join(f'#print axioms {t}\n' for t in ts)
    return s
def generate():
    small=[c for c in cases if c['q'] in (20,28)]
    other=[c for c in cases if c['q'] not in (20,28)]
    groups=[small,other[:8],other[8:16],other[16:]]
    return [(f'PathEvenFiniteGapCases{i}',module(g,i)) for i,g in enumerate(groups)]
if __name__=='__main__':
    out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
    for name,src in generate():
        assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',src,re.M)
        (out/(name+'.lean')).write_text(src)
        print(name,len(re.findall(r'^#print axioms ',src,re.M)),len(src))
