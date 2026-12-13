#!/usr/bin/env python3
"""CP298.4: split q39 residual coverage, guard exact lookup, keep public theorems.
Run after the pinned odd assembly (CP277). Independent arithmetic is not a
Lean certificate: every generated coverage row and final sum is kernel checked.
"""
from pathlib import Path
from collections import Counter
import sys,re
d=Path(sys.argv[1])/'PathUAM'
p,=d.glob('Path*TripleQ39.lean')
s=p.read_text()
# Freeze exact mathematical inputs observed in the effective source.
for needle in [
    'let j := (9*x)%13',
    '(if x%3=0 then 0 else -1) + (if j≠0 ∧ min j (13-j)≠k.val+1 then 1 else 0)',
    'private def repA : List ℤ := [-1,-1,-1,-1,1,1,1,1] ++ List.replicate 11 0',
    'private def repB : List ℤ := [-1,-1,-1,1,1,1] ++ List.replicate 13 0',
    'private def repC : List ℤ := [-1,-1,-1,-1,1,1,2] ++ List.replicate 12 0',
]:
    assert s.count(needle)==1,needle
rep={(-1,-1,-1,-1,1,1,1,1):28224,(-1,-1,-1,1,1,1):-122976,
     (-1,-1,-1,-1,1,1,2):14112}
def vec(k):
    return tuple((0 if x%3==0 else -1)+
                 int((j:=9*x%13)!=0 and min(j,13-j)!=k+1)
                 for x in range(1,20))
def pat(v):
    return tuple(sorted(x for x in v if x))
def viable(v):
    return sum(v)==0 and sum(map(abs,v))<=8
for k in range(6):
    c=vec(k); hist=Counter(); total=0
    assert not viable(tuple(-x for x in c))
    for i in range(19):
        for j in range(19):
            for b in (-1,1):
                v=tuple(-x+int(t==i)+b*int(t==j) for t,x in enumerate(c))
                if b==-1:
                    assert not viable(v)
                if viable(v):
                    assert pat(v) in rep
                if i<j or (b==1 and i==j):
                    if viable(v):
                        hist[pat(v)]+=1
                        total+=abs(rep[pat(v)])
    assert list(sorted(hist.values()))==[10,15,60] and total==3134880,(k,hist,total)
    assert hist[(-1,-1,-1,-1,1,1,1,1)]==60
    assert hist[(-1,-1,-1,1,1,1)]==10
    assert hist[(-1,-1,-1,-1,1,1,2)]==15
def replace(old,new):
    global s
    assert s.count(old)==1,old[:100]
    s=s.replace(old,new)
replace('''private def lookup (l : List ℤ) : ℤ :=
  if l.Perm repA then 28224 else if l.Perm repB then -122976 else if l.Perm repC then 14112 else 0''',
'''private def lookup (l : List ℤ) : ℤ :=
  if viable l 4 4 then
    if l.Perm repA then 28224 else if l.Perm repB then -122976 else if l.Perm repC then 14112 else 0
  else 0''')
replace('''  unfold lookup
  by_cases ha : l.Perm repA
  · rw [if_pos ha]; exact (scaled_perm l repA ha).trans rep_values.1
  rw [if_neg ha]
  by_cases hb : l.Perm repB
  · rw [if_pos hb]; exact (scaled_perm l repB hb).trans rep_values.2.1
  rw [if_neg hb]
  by_cases hc : l.Perm repC
  · rw [if_pos hc]; exact (scaled_perm l repC hc).trans rep_values.2.2
  rw [if_neg hc]
  exact scaled_dead l (((h.resolve_left ha).resolve_left hb).resolve_left hc)''',
'''  unfold lookup
  by_cases hv : viable l 4 4
  · rw [if_pos hv]
    by_cases ha : l.Perm repA
    · rw [if_pos ha]; exact (scaled_perm l repA ha).trans rep_values.1
    rw [if_neg ha]
    by_cases hb : l.Perm repB
    · rw [if_pos hb]; exact (scaled_perm l repB hb).trans rep_values.2.1
    rw [if_neg hb]
    by_cases hc : l.Perm repC
    · rw [if_pos hc]; exact (scaled_perm l repC hc).trans rep_values.2.2
    rw [if_neg hc]
    exact scaled_dead l (((h.resolve_left ha).resolve_left hb).resolve_left hc)
  · rw [if_neg hv]
    exact scaled_dead l hv''')
replace('''private theorem rep_values : scaledList repA=28224 ∧ scaledList repB= -122976 ∧ scaledList repC=14112 := by
  decide +kernel''',
'''private theorem rep_values : scaledList repA=28224 ∧ scaledList repB= -122976 ∧ scaledList repC=14112 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩''')
opts='set_option maxRecDepth 100000 in\nset_option maxHeartbeats 20000000 in\n'
old=opts+'''private theorem residual_table (k : Fin 6) (x : Target 19) :
    (residual k x).Perm repA ∨ (residual k x).Perm repB ∨ (residual k x).Perm repC ∨
      ¬viable (residual k x) 4 4 := by
  revert k x
  decide +kernel'''
parts=['''private abbrev cp2984Class (l : List ℤ) : Prop :=
  ¬viable l 4 4 ∨ l.Perm repA ∨ l.Perm repB ∨ l.Perm repC
''']
# The ordered-pair checks include the invalid index orders. Their proof does
# not depend on a target subtype inequality, avoiding free proof variables.
for kind,op in [('diff','-'),('plus','+')]:
    for k in range(6):
        for i in range(19):
            parts.append(opts+f'''private theorem cp2984_{kind}_{k}_{i} :
    ∀ j : Fin 19, cp2984Class (List.ofFn
      ((unit ({i} : Fin 19) {op} unit j)-vec ({k} : Fin 6))) := by
  decide +kernel
''')
        cases='\n'.join(f'  · exact cp2984_{kind}_{k}_{i}' for i in range(19))
        parts.append(f'''private theorem cp2984_{kind}_{k} (i : Fin 19) :
    ∀ j : Fin 19, cp2984Class (List.ofFn
      ((unit i {op} unit j)-vec ({k} : Fin 6))) := by
  fin_cases i
{cases}
''')
    cases='\n'.join(f'  · exact cp2984_{kind}_{k}' for k in range(6))
    parts.append(f'''private theorem cp2984_{kind} (k : Fin 6) :
    ∀ i j : Fin 19, cp2984Class (List.ofFn ((unit i {op} unit j)-vec k)) := by
  fin_cases k
{cases}
''')
parts.append('''private theorem residual_table (k : Fin 6) (x : Target 19) :
    (residual k x).Perm repA ∨ (residual k x).Perm repB ∨ (residual k x).Perm repC ∨
      ¬viable (residual k x) 4 4 := by
  have hh : cp2984Class (residual k x) := by
    rcases x with ⟨⟨i,j⟩,h⟩ | ⟨⟨i,j⟩,h⟩
    · exact cp2984_diff k i j
    · exact cp2984_plus k i j
  rcases hh with h | h | h | h
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
''')
replace(old,'\n'.join(parts).rstrip())
replace('''private theorem lookup_sum (k : Fin 6) : (∑ x : Target 19, (lookup (residual k x)).natAbs)=3134880 := by
  revert k
  decide +kernel''',
'''private theorem lookup_sum (k : Fin 6) : (∑ x : Target 19, (lookup (residual k x)).natAbs)=3134880 := by
  fin_cases k <;> decide +kernel''')
original=p.read_text()
assert re.findall(r'^#print axioms (\S+)',s,re.M)==re.findall(r'^#print axioms (\S+)',original,re.M)
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',s,re.M)
assert len(re.findall(r'^private theorem cp2984_(?:diff|plus)_\d+_\d+ :',s,re.M))==228
p.write_text(s)
print('CP298.4 q39: exact arithmetic replay; 228 independent ordered-pair coverage rows, 6 guarded sums; no kernel certification',flush=True)
