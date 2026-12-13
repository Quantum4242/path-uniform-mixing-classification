#!/usr/bin/env python3
"""CP298.16: memoized exact occupancy proofs for q39 representatives.
Apply after CP298.4 row-wise overlay. A candidate performance repair:
runner shutdown did not identify the exact slow declaration.
"""
from pathlib import Path
from functools import lru_cache
from math import comb
import re,sys
p,=(Path(sys.argv[1])/'PathUAM').glob('Path*TripleQ39.lean')
s=p.read_text()
reps={'A':(-1,-1,-1,-1,1,1,1,1)+(0,)*11,
      'B':(-1,-1,-1,1,1,1)+(0,)*13,
      'C':(-1,-1,-1,-1,1,1,2)+(0,)*12}
expected={'A':[0,0,0,0,576],'B':[0,0,0,36,9216],'C':[0,0,0,0,288]}
coeff={'A':28224,'B':-122976,'C':14112}
def ls(l):return '['+','.join(map(str,l))+']'
for name,l in reps.items():
    nz=tuple(x for x in l if x)
    anchor=f'private def rep{name} : List ℤ := {ls(nz)} ++ List.replicate {19-len(nz)} 0'
    assert s.count(anchor)==1,anchor
def viable(l,p,n):return sum(map(abs,l))<=p+n and sum(l)+p==n
@lru_cache(None)
def value(l,p,n):
    if not l:return int(p==n==0)
    if not viable(l,p,n):return 0
    return sum(comb(p,a)*comb(n,b)*value(l[1:],p-a,n-b)
               for a in range(p+1) for b in range(n+1) if l[0]+a-b==0)
opts='set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n'
out=[];memo={}
def rd(l,p,n):return f'fastWays {ls(l)} {p} {n}'
def make(l,p,n):
    key=l,p,n
    if key in memo:return memo[key]
    v=value(*key)
    children={}
    if l and viable(*key):
        for a in range(p+1):
            for b in range(n+1):
                if l[0]+a-b==0:children[a,b]=make(l[1:],p-a,n-b)
    name=f'cp29816Ways{len(memo)}';memo[key]=name
    head=opts+f'private theorem {name} : {rd(l,p,n)}={v} := by\n'
    if not l:
        out.append(head+'  decide +kernel\n');return name
    if not viable(*key):
        out.append(head+f'  rw [fastWays,if_neg (by decide +kernel : ¬viable {ls(l)} {p} {n})] <;> rfl\n')
        return name
    table={(a,b):comb(p,a)*comb(n,b)*value(l[1:],p-a,n-b)
           for a,b in children}
    assert sum(table.values())==v
    expr=''.join(f'if a={a} ∧ b={b} then {z} else ' for (a,b),z in table.items() if z)+'0'
    d=l[0];tail=ls(l[1:])
    # Constrain concrete sums with explicit finite congruence, not monolithic reduction.
    pr=head+f'''  rw [fastWays,if_pos (by decide +kernel : viable {ls(l)} {p} {n})]
  let tbl : ℕ → ℕ → ℕ := fun a b => {expr}
  have hs : (∑ a∈Finset.range ({p}+1),∑ b∈Finset.range ({n}+1),
      if ({d}:ℤ)+(a:ℤ)-(b:ℤ)=0 then
        ({p}:ℕ).choose a * ({n}:ℕ).choose b * fastWays {tail} ({p}-a) ({n}-b) else 0)=
      ∑ a∈Finset.range ({p}+1),∑ b∈Finset.range ({n}+1),tbl a b := by
    apply Finset.sum_congr rfl
    intro a ha
    have ha' : a<{p+1} := Finset.mem_range.mp ha
    apply Finset.sum_congr rfl
    intro b hb
    have hb' : b<{n+1} := Finset.mem_range.mp hb
    interval_cases a <;> interval_cases b
'''
    for a in range(p+1):
        for b in range(n+1):
            guard=f'({d}:ℤ)+({a}:ℤ)-({b}:ℤ)=0'
            if (a,b) not in children:
                pr+=f'    · rw [if_neg (by decide : ¬({guard}))] <;> decide +kernel\n'
            else:
                pr+=f'''    · rw [if_pos (by decide : {guard})]
      change ({p}:ℕ).choose {a} * ({n}:ℕ).choose {b} * {rd(l[1:],p-a,n-b)}=tbl {a} {b}
      rw [{children[a,b]}] <;> decide +kernel
'''
    pr+='  exact hs.trans (by decide +kernel)\n'
    out.append(pr);return name
for name,l in reps.items():
    vv=[value(l,k,k) for k in range(5)]
    assert vv==expected[name]
    assert sum(x*c for x,c in zip(vv,[10000*19**4,-12000*19**3,5000*19**2,-840*19,49]))==coeff[name]
    lemmas=[make(l,k,k) for k in range(5)]
    expr=f'10000*19^4*({rd(l,0,0)} : ℤ)-12000*19^3*({rd(l,1,1)} : ℤ)+5000*19^2*({rd(l,2,2)} : ℤ)-840*19*({rd(l,3,3)} : ℤ)+49*({rd(l,4,4)} : ℤ)'
    out.append(opts+f'''private theorem cp29816Rep{name} : scaledList rep{name}={coeff[name]} := by
  change {expr}={coeff[name]}
  simp only [{','.join(lemmas)}] <;> decide +kernel
''')
assert len(memo)==81,len(memo)
old='''set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem rep_values : scaledList repA=28224 ∧ scaledList repB= -122976 ∧ scaledList repC=14112 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩'''
assert s.count(old)==1
new='\n'.join(out)+'''
private theorem rep_values : scaledList repA=28224 ∧ scaledList repB= -122976 ∧ scaledList repC=14112 := by
  exact ⟨cp29816RepA,cp29816RepB,cp29816RepC⟩'''
t=s.replace(old,new)
assert re.findall(r'^#print axioms (\S+)',s,re.M)==re.findall(r'^#print axioms (\S+)',t,re.M)
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',t,re.M)
p.write_text(t)
print('CP298.16 q39: 81 exact shared occupancy states, three representative certificates; no kernel claim')
