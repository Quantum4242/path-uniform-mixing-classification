from pathlib import Path
import hashlib,re,sys
p,=Path(sys.argv[1]).glob('PathUAM/*TripleFinalBudget.lean')
raw=p.read_bytes()
assert hashlib.sha256(raw).hexdigest()=='e666d78055bccc2d293578857932e0e57af2ac49c14a9ff5fc967d03cfbea624'
s=raw.decode()
t=s.replace('simp [FreeMoments.charge,code,unit,Pi.add_apply,Finset.sum_add_distrib] at hc','simp [FreeMoments.charge,OddMoments.code,OddMoments.unit,Pi.add_apply,Finset.sum_add_distrib] at hc')
a='(∑ x ∈ differenceTargets b, (if trialCoeff (3*b+1) (code x)=withinMoment b then A else 0) +\n        (if trialCoeff (3*b+1) (code x)=singleMoment b then B else 0))'
b='(∑ x ∈ differenceTargets b, ((if trialCoeff (3*b+1) (code x)=withinMoment b then A else 0) +\n        (if trialCoeff (3*b+1) (code x)=singleMoment b then B else 0)))'
assert t.count(a)==1 and t!=s
t=t.replace(a,b)
assert re.findall(r'^#print axioms .+$',s,re.M)==re.findall(r'^#print axioms .+$',t,re.M)
assert not re.search(r'\b(sorry|admit|native_decide)\b|^\s*axiom\s',t,re.M)
p.write_text(t)
print('PASS TripleFinalBudget two targeted corrections')
