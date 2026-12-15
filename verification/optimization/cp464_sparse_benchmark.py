"""Emit a single controlled benchmark from exact original q130_b1 data.
Both paths import the same original definitions. Neither proof references
the previously proved row_certificate or basis_certificate.
The sparse support is checked against every original entry.
"""
import ast,json,re,sys
from pathlib import Path
w,out=map(Path,sys.argv[1:3])
s=(w/'PathUAM/PathEvenFiniteCases3Q130B1.lean').read_text()
def data(n):
    m=re.search(r'^def '+n+r'\s*:[^\n]+? := (!\[.*?)(?=^\S|\Z)',s,re.M|re.S)
    assert m,n
    return ast.literal_eval(m[1].replace('!','').strip())
M,E,A,free,pivot,scale=map(data,('M','E','A','free','pivot','scale'))
assert (len(M),len(M[0]),len(E),len(A[0]))==(96,32,24,8)
rs=[[k for k,x in enumerate(row) if x] for row in E]
bs=[[k for k,j in enumerate(pivot) if row[j]] for row in M]
assert sum(map(len,rs))==213 and sum(map(len,bs))==260
def vec(rows):
    return '!['+','.join('{'+','.join(map(str,row))+'}' if row else '∅' for row in rows)+']'
def head(n):
    m=re.search(r'^theorem '+n+r'\s*:(.*?) := by',s,re.M|re.S)
    assert m,n
    return 'theorem '+n+' :'+m[1]+' := by\n'
heads={n:head(n) for n in ('row_certificate','basis_certificate')}
header="""import PathUAM.PathEvenFiniteCases3Q130B1
open scoped BigOperators
open PathUAM.EvenFinitePrune.Concrete.q130_b1
set_option maxRecDepth 100000
set_option maxHeartbeats 0
"""
def finish(ns,names):
    return 'end '+ns+'\n'+''.join('#print axioms '+ns+'.'+n+'\n' for n in names)
dense=header+'namespace CP464Dense\n'+''.join(h+'  decide +kernel\n\n' for h in heads.values())+finish('CP464Dense',heads)
sparse=header+'namespace CP464Sparse\n'+"""
theorem sum_support {n : ℕ} (S : Finset (Fin n))
    (f g : Fin n → ℤ) (h : ∀ i, i ∉ S → f i = 0) :
    (∑ i, f i * g i) = ∑ i ∈ S, f i * g i := by
  symm
  apply Finset.sum_subset (Finset.subset_univ S)
  intro i _ hi
  rw [h i hi, zero_mul]

"""+'def rowSupport : Fin 24 → Finset (Fin 96) := '+vec(rs)+'\n'+'def basisSupport : Fin 96 → Finset (Fin 24) := '+vec(bs)+'\n'+"""
theorem row_support : ∀ i l, l ∉ rowSupport i → E i l = 0 := by
  decide +kernel
theorem basis_support : ∀ i l, l ∉ basisSupport i → M i (perm (.inr l)) = 0 := by
  decide +kernel

theorem row_check : ∀ i j, (∑ l ∈ rowSupport i, E i l*M l j)=scale i*
    ((if j=pivot i then 1 else 0)-∑ l, if j=free l then A i l else 0) := by
  decide +kernel

theorem basis_check : ∀ i j, M i (perm (.inl j))+
    ∑ l ∈ basisSupport i,M i (perm (.inr l))*A l j=0 := by
  decide +kernel

"""+heads['row_certificate']+"""  intro i j
  calc
    (∑ l, E i l*M l j) = ∑ l ∈ rowSupport i, E i l*M l j :=
      sum_support (rowSupport i) (E i) (fun l => M l j) (row_support i)
    _ = _ := row_check i j

"""+heads['basis_certificate']+"""  intro i j
  rw [sum_support (basisSupport i) (fun l => M i (perm (.inr l)))
    (fun l => A l j) (basis_support i)]
  exact basis_check i j

"""+finish('CP464Sparse',['sum_support','row_support','basis_support','row_check','basis_check',*heads])
out.mkdir(parents=True,exist_ok=True)
(out/'CP464Dense.lean').write_text(dense)
(out/'CP464Sparse.lean').write_text(sparse)
(out/'benchmark.json').write_text(json.dumps({'sector':'q130_b1','dense_product_terms':92160,'one_sided_support_terms':8896,'support_entry_checks':4608,'note':'row/basis only; excludes support overhead and column proof; not a full Cases speedup'},indent=2)+'\n')
