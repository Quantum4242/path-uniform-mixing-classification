#!/usr/bin/env python3
"""CP298.3: guarded row-wise q35 coefficient certificate, candidate only.
Apply to assembled PathUAM after CP277. Never change original theorem or audit.
Every computed integer is still proved by Lean's kernel.
"""
import re, sys
from pathlib import Path
from functools import lru_cache
from math import comb

root=Path(sys.argv[1])/"PathUAM"
p,=root.glob("Path*Q35Mixing.lean")
r,=root.glob("Path*Q35Relations.lean")
lat,=root.glob("Path*Q35Lattice.lean")
s=p.read_text()
assert "def lattice (a b c d e : ℤ) : Vec := ![b+e, a+c, a+d, b+d, c, b+e, a, a+e, b+c, d, b+d, a+c, a+e, b, e, b+c, a+d]" in lat.read_text()
body=re.search(r"def shortAxes : List Axes := \[([\s\S]*?)\]",r.read_text())[1]
axes=[tuple(map(int,m.split(","))) for m in re.findall(r"\(([-\d,]+)\)",body)]
def lattice(t):
    a,b,c,d,e=t
    return (b+e,a+c,a+d,b+d,c,b+e,a,a+e,b+c,d,b+d,a+c,a+e,b,e,b+c,a+d)
zero=(0,)*17
rels=set(map(lattice,axes))-{zero}
assert len(axes)==73 and len(rels)==72
def viable(l,p,n):
    return sum(map(abs,l))<=p+n and sum(l)+p==n
@lru_cache(None)
def ways(l,p,n):
    if not viable(l,p,n): return 0
    if not l: return int(p==n==0)
    d,*tail=l
    return sum(comb(p,a)*comb(n,d+a)*ways(tuple(tail),p-a,n-d-a)
               for a in range(p+1) if 0<=d+a<=n)
@lru_cache(None)
def coeff(l):
    return sum(a*ways(l,k,k) for k,a in enumerate(
        (10000*17**4,-12000*17**3,5000*17**2,-840*17,49)))
patterns={}
def error(v):
    ans=0
    for c in rels:
        t=tuple(sorted(x-y for x,y in zip(v,c)))
        if viable(t,4,4):
            z=coeff(t)
            patterns[t]=z
            ans+=z
    return ans
def vector(i,j,b):
    v=[0]*17; v[i]+=1; v[j]+=b
    return tuple(v)
mass=error(zero)
diff=[[error(vector(i,j,-1)) if i<j else 0 for j in range(17)] for i in range(17)]
plus=[[error(vector(i,j,1)) if i<=j else 0 for j in range(17)] for i in range(17)]
assert len(patterns)==5
assert sorted(patterns.values())==[-118944,1764,3528,14112,28224]
assert abs(mass)+2*sum(abs(x) for row in diff+plus for x in row)==31239432

old="theorem total_error_exact : totalError = 31239432 := by decide +kernel"
assert s.count(old)==1
# Keep options local to each generated declaration.
prefix="set_option maxRecDepth 100000 in\nset_option maxHeartbeats 20000000 in\n"
anchor=prefix+old
assert s.count(anchor)==1
guard="""private theorem cp2983_dead (v : Vec)
    (h : ¬ viable (List.ofFn v) 4 4) : scaledFree v = 0 := by
  have hz (k : ℕ) (hk : k≤4) : singleWays (List.ofFn v) k k=0 := by
    rw [singleWays_eq]
    apply ways_zero
    intro hv
    apply h
    unfold viable at hv ⊢
    omega
  simp [scaledFree,hz 0 (by decide),hz 1 (by decide),hz 2 (by decide),
    hz 3 (by decide),hz 4 (by decide)]

private def cp2983FastError (v : Vec) : ℤ :=
  ∑ c ∈ relations.erase 0,
    if viable (List.ofFn (v-c)) 4 4 then scaledFree (v-c) else 0

private theorem cp2983_fast_eq (v : Vec) :
    errorScaled v = cp2983FastError v := by
  unfold errorScaled cp2983FastError
  apply Finset.sum_congr rfl
  intro c hc
  split
  next h => rfl
  next h => exact cp2983_dead _ h
"""
def matrix(name,rows):
    return "private def "+name+" : Fin 17 → Fin 17 → ℤ :=\n  !["+ ",\n    ".join("!["+ ",".join(map(str,row))+"]" for row in rows)+"]\n"
parts=[guard,matrix("cp2983Diff",diff),matrix("cp2983Plus",plus)]
for kind,op,cmp,table in [("diff","-","<","cp2983Diff"),("plus","+","≤","cp2983Plus")]:
    for i in range(17):
        # No subtype proof occurs in the numerical goal.
        parts.append(prefix+f"""private theorem cp2983_{kind}_{i} (j : Fin 17) :
    ({i} : Fin 17) {cmp} j →
    errorScaled (unit {i} {op} unit j) = {table} {i} j := by
  fin_cases j <;> intro hj <;> first | (exfalso; omega) | (rw [cp2983_fast_eq]; decide +kernel)
""")
    cases="\n".join(f"  · exact cp2983_{kind}_{i}" for i in range(17))
    parts.append(f"""private theorem cp2983_{kind} (i j : Fin 17) (h : i {cmp} j) :
    errorScaled (unit i {op} unit j) = {table} i j := by
  revert j h
  fin_cases i
{cases}
""")
parts.append(f"""private def cp2983Target : Target 17 → ℤ
  | .inl ⟨(i,j),_⟩ => cp2983Diff i j
  | .inr ⟨(i,j),_⟩ => cp2983Plus i j

private theorem cp2983_target (x : Target 17) :
    errorScaled (code x) = cp2983Target x := by
  rcases x with ⟨⟨i,j⟩,h⟩ | ⟨⟨i,j⟩,h⟩
  · exact cp2983_diff i j h
  · exact cp2983_plus i j h

{prefix}private theorem cp2983_zero : errorScaled 0 = {mass} := by
  rw [cp2983_fast_eq]
  decide +kernel

{prefix}theorem total_error_exact : totalError = 31239432 := by
  unfold totalError
  rw [cp2983_zero]
  simp_rw [cp2983_target]
  decide +kernel
""")
out=s.replace(anchor,"\n".join(parts).rstrip())
assert re.findall(r"^#print axioms (\S+)",s,re.M)==re.findall(r"^#print axioms (\S+)",out,re.M)
assert not re.search(r"\b(?:sorry|admit|native_decide)\b|^\s*axiom\s",out,re.M)
assert out.count("private theorem cp2983_diff_")==17 and out.count("private theorem cp2983_plus_")==17
p.write_text(out)
print("CP298.3 q35 candidate: 34 row proofs, 289 original targets, 5 viable residual patterns, exact error 31239432; not kernel certification",flush=True)
