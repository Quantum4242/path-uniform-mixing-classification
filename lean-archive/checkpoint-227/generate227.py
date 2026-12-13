#!/usr/bin/env python3
"""Generate concrete certificate modules for all remaining 22 sectors.
Uses CP223 data, exact monic polynomial division, and explicit finite
coordinate permutations. No trust is placed in the original relation
list: the resulting R is the output of the verified searchFree.
The generator is a candidate until the generated Lean modules compile.
"""
import json,re,sys
from pathlib import Path
from functools import lru_cache
here=Path(__file__).resolve().parent
data=here.parent/'checkpoint-223'
cases=json.loads((data/'finite-reconstruction.json').read_text())['cases']
witness={(c['q'],c['b']):c for c in json.loads((data/'row-witnesses.json').read_text())['cases']}
def div(a,p):
    a=a.copy();d=len(p)-1
    q=[0]*max(0,len(a)-d)
    assert p[-1]==1
    for i in range(len(a)-1,d-1,-1):
        z=a[i];q[i-d]=z
        for j,v in enumerate(p):a[i-d+j]-=z*v
    assert not any(a[d:])
    return q,a[:d]
@lru_cache(None)
def phi(n):
    a=[-1]+[0]*(n-1)+[1]
    for d in range(1,n):
        if n%d==0:
            a,rr=div(a,phi(d))
            assert not any(rr)
    return a
def poly(a):
    ts=[]
    for i,v in enumerate(a):
        if not v:continue
        if i==0:t=str(v)
        elif v==1:t=f'X^{i}'
        elif v==-1:t=f'(-X^{i})'
        else:t=f'({v}:ℚ[X])*X^{i}'
        ts.append(t)
    return ' + '.join(ts) or '0'
def vec(a):return '!['+','.join(map(str,a))+']'
def mat(a):return '!['+',\n  '.join(map(vec,a))+']'
def header(imports,ns):
    return ''.join(f'import PathUAM.{x}\n' for x in imports)+f'\nnoncomputable section\nopen Polynomial\nopen scoped BigOperators\nnamespace {ns}\nopen EvenParity EvenGlobalCover\n\n'
P='PathUAM.EvenFinitePrune'
pilot={int(x) for x in re.findall(r'^theorem cyc_(\d+)',(here.parent/'checkpoint-224/PathEvenFinitePilot.lean').read_text(),re.M)}
selected=[c for c in cases if c['q'] not in (20,28)]
orders=sorted({d for c in selected for d in range(1,2*c['q']+1) if (2*c['q'])%d==0}-pilot)
def cyc_module():
    ns=P+'.Concrete'
    s=header(['PathEvenFinitePilot','PathEvenFiniteReconstruction'],ns)
    s+='open PathUAM.EvenFinitePrune.Pilot\n\n'
    ts=[]
    for N in orders:
        ds=[d for d in range(1,N) if N%d==0];p=poly(phi(N))
        right=' * '.join(f'cyclotomic {d} ℚ' for d in ds)
        nz=f'(cyclotomic_ne_zero {ds[0]} ℚ)'
        for d in ds[1:]:nz=f'(mul_ne_zero {nz} (cyclotomic_ne_zero {d} ℚ))'
        divisors=','.join(map(str,[N]+ds))
        rw=', '.join(f'cyc_{d}' for d in ds)
        s+=f'''theorem cyc_{N} : cyclotomic {N} ℚ = {p} := by
  let Q : ℚ[X] := {right}
  have hQ : Q ≠ 0 := {nz}
  have h : cyclotomic {N} ℚ * Q = X^{N}-1 := by
    have H := prod_cyclotomic_eq_X_pow_sub_one (n := {N}) (by decide) ℚ
    rw [show Nat.divisors {N} = {{{divisors}}} by decide +kernel] at H
    simpa [Q,Finset.prod_insert,mul_assoc] using H
  have h' : ({p}) * Q = X^{N}-1 := by
    dsimp [Q]
    rw [{rw}]
    ring
  exact mul_right_cancel₀ hQ (h.trans h'.symm)

'''
        ts.append(f'{ns}.cyc_{N}')
    return s+f'end {ns}\n'+''.join(f'#print axioms {t}\n' for t in ts)
def group_module(group):
    ns=P+'.Concrete'
    s=header(['PathEvenFiniteCyclotomic'],ns)
    s+='open PathUAM.EvenFinitePrune.Pilot\n\n'
    ts=[]
    for c in group:
        q,b,n=c['q'],c['b'],c['n'];w=witness[q,b]
        N=2*q;m=q//2-1;par='true' if c['indices'][0]%2 else 'false'
        D=len(w['phi'])-1;d=len(c['free']);r=len(c['pivots'])
        p=phi(N);assert p==w['phi']
        qs=[];cols=[]
        for j in c['indices']:
            v=[0]*N;v[j]+=1;v[N-j]+=1
            Q,R=div(v,p);qs.append(Q);cols.append(R+[0]*(D-len(R)))
        M=[[col[i] for col in cols] for i in range(D)]
        E=[]
        for row in w['rows']:
            a=[0]*D
            for i,v in row['terms']:a[i]=int(v)
            E.append(a)
        scale=[int(row['scale']) for row in w['rows']]
        free,pivot,A=c['free'],c['pivots'],c['A']
        assert sorted(free+pivot)==list(range(n))
        assert all(v==1 for v in c['den'])
        for i in range(r):
            for j in range(n):
                h=int(j==pivot[i])-sum(A[i][l] for l in range(d) if free[l]==j)
                assert sum(E[i][l]*M[l][j] for l in range(D))==scale[i]*h
        for i in range(D):
            for j in range(d):
                assert M[i][free[j]]+sum(M[i][pivot[l]]*A[l][j] for l in range(r))==0
        inv=[f'Sum.inl ({free.index(j)}:Fin {d})' if j in free else f'Sum.inr ({pivot.index(j)}:Fin {r})' for j in range(n)]
        k=f'q{q}_b{b}'; qvec=vec(['('+poly(z)+')' for z in qs])
        s+=f'''namespace {k}

def M : Fin {D} → Fin {n} → ℤ := {mat(M)}
def free : Fin {d} → Fin {n} := {vec(free)}
def pivot : Fin {r} → Fin {n} := {vec(pivot)}
def A : Fin {r} → Fin {d} → ℤ := {mat(A)}
def E : Fin {r} → Fin {D} → ℤ := {mat(E)}
def scale : Fin {r} → ℤ := {vec(scale)}
def Q : Fin {n} → ℚ[X] := {qvec}
def decode : Fin {n} → Fin {d} ⊕ Fin {r} := {vec(inv)}
def perm : Fin {d} ⊕ Fin {r} ≃ Fin {n} where
  toFun := Sum.elim free pivot
  invFun := decode
  left_inv := by decide +kernel
  right_inv := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_certificate : ∀ i j, (∑ l, E i l*M l j)=scale i*
    ((if j=pivot i then 1 else 0)-∑ l, if j=free l then A i l else 0) := by
  decide +kernel

theorem scale_ne_zero : ∀ i,scale i≠0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem basis_certificate : ∀ i j, M i (perm (.inl j))+
    ∑ l,M i (perm (.inr l))*A l j=0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem column_certificate : ∀ j : Fin (sectorSize {m} {par}),
    X^((sectorEmbedding {m} {par} j).val+1)+
    X^(modulus {m}*2-((sectorEmbedding {m} {par} j).val+1)) =
      (∑ i : Fin {D}, C (M i j:ℚ)*X^i.val)+cyclotomic (modulus {m}*2) ℚ*Q j := by
  intro j
  change Fin {n} at j
  fin_cases j <;>
    norm_num [M,Q,sectorEmbedding,modulus,Fin.sum_univ_succ,cyc_{N},Matrix.cons_val_zero,Matrix.cons_val_succ] <;> ring

theorem frequency_kernel (c : Fin (sectorSize {m} {par}) → ℤ) :
    Phase.freq (fun i => energy {m} (sectorEmbedding {m} {par} i)) c=0 ↔
      ∀ i,(∑ j,M i j*c j)=0 :=
  sector_matrix_kernel {m} {par} {D} (by decide +kernel) M Q column_certificate c

theorem physical_reconstruction (c : Fin (sectorSize {m} {par}) → ℤ)
    (hc : Phase.freq (fun i => energy {m} (sectorEmbedding {m} {par} i)) c=0) :
    ∀ i,c (perm (.inr i))=∑ j,A i j*c (perm (.inl j)) :=
  reconstruction_of_witnesses M free pivot A E scale scale_ne_zero row_certificate c
    ((frequency_kernel c).mp hc)

def R : Finset (Fin {n} → ℤ) := shortSet perm A 10

theorem complete_list (c : Fin (sectorSize {m} {par}) → ℤ)
    (hw : OddMoments.weight c≤10) :
    Phase.freq (fun i => energy {m} (sectorEmbedding {m} {par} i)) c=0 ↔ c∈R :=
  relation_list_complete _ perm A M frequency_kernel physical_reconstruction basis_certificate c hw

end {k}

'''
        ts.extend(f'{ns}.{k}.{name}' for name in ['row_certificate','scale_ne_zero','basis_certificate','column_certificate','frequency_kernel','physical_reconstruction','complete_list'])
    return s+f'end {ns}\n'+''.join(f'#print axioms {t}\n' for t in ts)
def generate():
    groups=[selected[:8],selected[8:16],selected[16:]]
    return [('PathEvenFiniteCyclotomic',cyc_module())]+[(f'PathEvenFiniteCases{i+1}',group_module(g)) for i,g in enumerate(groups)]
if __name__=='__main__':
    out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
    for name,src in generate():
        assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',src,re.M)
        (out/(name+'.lean')).write_text(src)
        print(name,len(re.findall(r'^#print axioms ',src,re.M)),len(src))
