#!/usr/bin/env python3
"""CP298.4 q20 b0 pilot: shared recursion, degree pruning, guarded zero branch.

After CP292, replace only the coefficient module proof. Each computed value
must be proved by Lean, with short kernel leaves and one-step recurrence
proofs. The Python memo table is a proof generator, not a trusted oracle.
"""
from pathlib import Path
from collections import Counter
from functools import lru_cache
from itertools import product
import re,sys
d=Path(sys.argv[1])/'PathUAM'
base=d/'PathEvenFiniteGapQ20B0Base.lean'
p=d/'PathEvenFiniteGapQ20B0Coeff.lean'
s=p.read_text();b=base.read_text()
keys=re.findall(r'!\[([^\]\n]+)\]',re.search(r'^def keys : Finset Key := \{\s*([\s\S]*?)\}',b,re.M)[1])
rows=[tuple(map(int,k.split(','))) for k in keys]
values={tuple(map(int,k.split(','))):int(v) for k,v in re.findall(r'if k = !\[([^\]\n]+)\] then (-?\d+) else',b)}
assert len(rows)==len(set(rows))==len(values)==13 and set(rows)==set(values)
assert all(len(h)==9 and sum(h)==5 and sum(i*m for i,m in enumerate(h))<=8 for h in rows)
words=((),(1,1),(1,1,1,1),(2,))
amp=(20000*25,-3707*5,127,-1336*5)
def pat(h):return tuple(i for i,m in enumerate(h) for _ in range(m))
def vec(h):return '!['+','.join(map(str,h))+']'
def ls(xs):return '['+','.join(map(str,xs))+']'
def word(w):return '['+','.join('false' if a==1 else 'true' for a in w)+']'
def hist(p):return '(cp294Hist '+ls(p)+')'
def move(p,x,y):
    t=list(p);t.remove(x);t.append(y);return tuple(sorted(t))
@lru_cache(None)
def val(w,K,p):
    assert max(p)<=K
    if sum(p)>sum(w):return 0
    if not w:return int(not any(p))
    a,*rest=w;rest=tuple(rest)
    return sum(m*(val(rest,K+a,move(p,x,x+a))+val(rest,K+a,move(p,x,abs(x-a)))) for x,m in Counter(p).items())
out=['private def cp294Hist (p : List ℕ) : IHist :=\n  fun j => (p.map (fun x => iIndicator x j)).sum\n']
out.append("private theorem cp296_read_outside {n : ℕ} (b : Bool) (ds : List Bool)\n    (v : Fin n → ℤ) (K : ℕ) (hk : ∀ i, (v i).natAbs ≤ K)\n    (hw : EvenFourier.wordDegree ds < OddMoments.weight v) :\n    iScaledRead n b ds K (iCounts v) = 0 := by\n  have h := scaledRead_cast n b ds K (iCounts v)\n  rw [cast_counts, EvenHistogramRead.scaledRead_exact b ds v K hk,\n    read_outside b ds v hw, mul_zero] at h\n  exact_mod_cast h\n")
memo={}
opts='set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n'
def rd(w,K,p):return f'iScaledRead 5 false {word(w)} {K} {hist(p)}'
def num(x):return f'({x}:ℤ)'
def make(w,K,p):
    key=(w,K,p)
    if key in memo:return memo[key]
    v=val(w,K,p);h=hist(p)
    children={}
    if sum(p)<=sum(w) and len(w)>3:
        a=w[0];rest=w[1:]
        for x,m in Counter(p).items():
            up,dn=move(p,x,x+a),move(p,x,abs(x-a))
            children[x]=(up,dn,make(rest,K+a,up),make(rest,K+a,dn))
    name='cp294Read'+str(len(memo));memo[key]=name
    header=opts+f'private theorem {name} : {rd(w,K,p)}={num(v)} := by\n'
    if sum(p)>sum(w):
        assert v==0
        proof=header+f'''  let v : Fin 5 → ℤ := {vec(p)}
  have hh : {h}=iCounts v := by
    funext j
    simp [v,cp294Hist,iCounts,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> ring
  rw [hh]
  apply cp296_read_outside
  · intro i
    fin_cases i <;> decide +kernel
  · decide +kernel
'''
        out.append(proof);return name
    if not children:
        out.append(header+'  decide +kernel\n');return name
    a=w[0];rest=w[1:];flag='false' if a==1 else 'true'
    table={x:m*(val(rest,K+a,up)+val(rest,K+a,dn)) for x,m in Counter(p).items() for up,dn,_,_ in [children[x]]}
    assert sum(table.values())==v
    expr=''.join(f'if k={x} then {num(t)} else ' for x,t in sorted(table.items()) if t)+'0'
    def read_at(k,t):return f'iScaledRead 5 false {word(rest)} {K+a} (iTransfer {h} {k} {t})'
    proof=header+f'''  rw [iScaledRead]
  rw [show iOffset false {flag}=0 by decide,if_pos rfl,zero_add]
  let tbl : ℕ → ℤ := fun k => {expr}
  have hs : (∑ k∈Finset.range {K+1},
      (if {h} k=0 then 0 else {h} k*
        ({read_at("k",f"(k+{a})")}+{read_at("k",f"(EvenHistogramRead.lower k {a})")})))=
      ∑ k∈Finset.range {K+1},tbl k := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k<{K+1} := Finset.mem_range.mp hk
    interval_cases k
'''
    for x in range(K+1):
        if x not in children:
            proof+=f'    · rw [if_pos (show {h} {x}=0 by decide +kernel)] <;> decide +kernel\n'
        else:
            up,dn,u,l=children[x]
            proof+=f'''    · rw [if_neg (show {h} {x}≠0 by decide +kernel)]
      change {h} {x}*({read_at(x,x+a)}+{read_at(x,abs(x-a))})=tbl {x}
      have hu : iTransfer {h} {x} {x+a}={hist(up)} := by
        funext j
        simp only [iTransfer,cp294Hist,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        ring
      have hl : iTransfer {h} {x} {abs(x-a)}={hist(dn)} := by
        funext j
        simp only [iTransfer,cp294Hist,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        ring
      simp only [hu,hl,{u},{l}] <;> decide +kernel
'''
    # Use definitional equality, not rw's restricted matching, for the
    # degree(false/true) and closed K arithmetic in the recurrence.
    proof+='  exact hs.trans (by decide +kernel)\n'
    out.append(proof);return name
keynames=[]
for i,row in enumerate(rows):
    pp=pat(row);v=values[row];vv=vec(row);h=hist(pp)
    rds={(a,c):make(words[a]+words[c],8,pp) for a,c in product(range(4),repeat=2)}
    vals=[[val(words[a]+words[c],8,pp) for c in range(4)] for a in range(4)]
    assert sum(amp[a]*amp[c]*vals[a][c] for a,c in product(range(4),repeat=2))==v,(row,v)
    M='!['+','.join(vec(x) for x in vals)+']'
    name=f'cp294Key{i}';keynames.append(name)
    pr=opts+f'''private theorem {name} : lookup {vv}=iNumerator 5 false 8 (liftKey {vv}) := by
  have hh : liftKey {vv}={h} := by
    funext j
    by_cases hj : j<9
    · interval_cases j <;> decide +kernel
    · simp only [liftKey,dif_neg hj,cp294Hist,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,iIndicator]
      '''+('\n      '.join(f'have h{x} : {x}≠j := by omega' for x in sorted(set(pp))))+'\n      simp ['+','.join('h'+str(x) for x in sorted(set(pp)))+f''']
  rw [hh]
  symm
  unfold iNumerator
  let M : Fin 4 → Fin 4 → ℤ := {M}
  calc
    _ = ∑ a : Fin 4,∑ c : Fin 4,iAmplitude 5 a*iAmplitude 5 c*M a c := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro c _
      apply congrArg (fun z : ℤ => iAmplitude 5 a*iAmplitude 5 c*z)
      fin_cases a <;> fin_cases c
'''
    for a,c in product(range(4),repeat=2):
        pr+=f'      · change {rd(words[a]+words[c],8,pp)}={num(vals[a][c])}\n        exact {rds[a,c]}\n'
    pr+='    _ = _ := by decide +kernel\n'
    out.append(pr)
pat0=r'^set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem checked_coefficients : ∀ k∈keys,lookup k=iNumerator 5 false 8 \(liftKey k\) := by\n  decide \+kernel'
ms=list(re.finditer(pat0,s,re.M));assert len(ms)==1
m=ms[0];head=m[0].removesuffix('  decide +kernel')
tail='  intro k hk\n  simp only [keys,Finset.mem_insert,Finset.mem_singleton] at hk\n  rcases hk with '+' | '.join(['rfl']*len(rows))+'\n'+''.join(f'  · exact {x}\n' for x in keynames)
t=s[:m.start()]+'\n'.join(out)+'\n'+head+tail.rstrip('\n')+s[m.end():]
# In this isolated module the theorem owner and audit inventory remain unchanged.
audit=r'^#print axioms (\S+)[ \t]*$'
assert re.findall(audit,s,re.M)==re.findall(audit,t,re.M)
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',t,re.M)
assert len(memo)==len(set(memo.values()))
p.write_text(t)
print('CP298.4: checked independent arithmetic for 13 coefficients;',len(memo),'distinct proof states;',len(t),'Lean source bytes; no kernel claim yet',flush=True)
