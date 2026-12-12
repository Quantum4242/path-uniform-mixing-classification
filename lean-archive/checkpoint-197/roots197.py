#!/usr/bin/env python3
"""Replace only certificate root proof bodies; preserve root propositions.
Requires full local row generation before this script."""
from pathlib import Path
import re,sys
w=Path(sys.argv[1]); targets=Path(sys.argv[2]); d=w/'PathUAM'
data=(d/'PathEvenCertificateData.lean').read_text()
rows=[]
rx=re.compile(r'^⟨(⟨.*⟩),(\[[^\]]*\]),(\[[^\]]*\])⟩,?$')
for line in data.splitlines():
    line=line.strip()
    if line.startswith('⟨⟨'):
        m=rx.fullmatch(line); assert m,line[:200]
        rows.append(m.groups()[:2])
assert len(rows)==6473
p=d/'PathEvenCertificateRoots.lean'; old=p.read_text()
start=old.index('def trialExpr '); end=old.index('def checkTrial ',start)
core=old[start:end]
ns='PathUAM.EvenReadCertificate.Generated'
root="""import PathUAM.PathEvenLocalCertificate

noncomputable section
open scoped BigOperators
namespace PathUAM.EvenReadCertificate.Generated
open EvenPolynomialRead

"""+core+"""theorem trial_value_local (x : ℝ) (b : Bool) (K : ℕ) (h : List ℤ)
    (rs : List (Key × P)) (p : P)
    (href : ∀ z∈rs, value x z.2=semantic x z.1)
    (hc : (trialExpr b K h).run (fun k => localLookup k rs)=some (trim p)) :
    value x (trialP b K (asHist h))=value x p := by
  have hg (q : Key) (v : P) (hv : localLookup q rs=some v) :
      value x v=semantic x q := href (q,v) (localLookup_mem q v rs hv)
  have H := run_sound x _ hg (trialExpr b K h) (trim p) hc
  rw [value_trim,trialExpr_val] at H
  exact H.symm

end PathUAM.EvenReadCertificate.Generated
#print axioms PathUAM.EvenReadCertificate.Generated.trialExpr_val
#print axioms PathUAM.EvenReadCertificate.Generated.trial_value_local
"""
p.write_text(root)
a=(w/'audit-targets.txt').read_text().splitlines(); agg=(w/'PathUAM.lean').read_text().splitlines()
obsolete={ns+'.table_size',ns+'.all_blocks',ns+'.trial_value_checked'}
a=[l for l in a if l.split()[-1] not in obsolete]
agg=[l for l in agg if not (l.startswith('#print axioms ') and l.split()[-1] in obsolete)]
a.append('PathEvenCertificateRoots '+ns+'.trial_value_local')
agg.append('#print axioms '+ns+'.trial_value_local')
# The table and its historical block checker remain archived, but are not
# imports of the production aggregate or targets of the active audit.
legacy={'PathEvenCertificateBlocksA','PathEvenCertificateBlocksB'}
legacy_names={l.split()[-1] for l in a if l.split()[0] in legacy}
a=[l for l in a if l.split()[0] not in legacy]
agg=[l for l in agg if l not in {'import PathUAM.'+n for n in legacy} and not (l.startswith('#print axioms ') and l.split()[-1] in legacy_names)]
pat=re.compile(r'^  exact trial_value_checked x (true|false) (\d+) (\[[^\]]*\]) (\[[^\]]*\]) (\[[^\]]*\]) \(by decide\)$',re.M)
nroot=0
for p in sorted(d.glob('PathEvenCertificateValues*.lean')):
    old=p.read_text(); deps=set(); n=0
    def convert(m):
        global nroot,n
        b,K,h,ref,p=m.groups()
        js=[int(x.strip()) for x in ref[1:-1].split(',') if x.strip()]
        assert all(0<=j<len(rows) for j in js)
        deps.update(f'PathEvenLocalRows{j//64:03d}' for j in js)
        literal='['+','.join('('+rows[j][0]+','+rows[j][1]+')' for j in js)+']'
        out=[f'  apply trial_value_local x {b} {K} {h} {literal} {p}']
        if not js:
            out+=['  · simp']
        else:
            out+=['  · intro z hz','    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz']
            if len(js)==1:
                out+=['    subst z',f'    exact GeneratedLocal.row_{js[0]} x']
            else:
                out+=['    rcases hz with '+'|'.join(['rfl']*len(js))]
                out += [f'    · exact GeneratedLocal.row_{j} x' for j in js]
        out+=['  · decide +kernel']
        n+=1;nroot+=1
        return '\n'.join(out)
    new=pat.sub(convert,old)
    assert n>0 and 'trial_value_checked' not in new
    # Exact textual equality of each theorem header and proposition.
    heads=lambda x:re.findall(r'^theorem root_\d+[\s\S]*? := by$',x,re.M)
    assert heads(old)==heads(new) and len(heads(old))==n
    new='\n'.join('import PathUAM.'+m for m in sorted(deps))+'\n'+new
    p.write_text(new)
    print(p.stem,'roots',n,'imports',len(deps))
    assert '#print axioms' in new
    with targets.open('a') as f:f.write(p.stem+'\n')
assert nroot>0
# Guard against accidentally leaving a dependency on the discarded table proofs.
for p in d.glob('*.lean'):
    if p.stem in legacy: continue
    s=p.read_text()
    assert not any('import PathUAM.'+n in s for n in legacy),p
    assert 'trial_value_checked' not in s,p
# The two legacy files are recoverable from the original generator and archived commits.
for n in legacy:(d/(n+'.lean')).unlink()
(w/'audit-targets.txt').write_text('\n'.join(a)+'\n')
(w/'PathUAM.lean').write_text('\n'.join(agg)+'\n')
print('ROOTS',nroot,'preserved exact statements; active modules',len(list(d.glob('*.lean'))),'audit targets',len(a),'aggregate',sum(l.startswith('#print axioms ') for l in agg))
