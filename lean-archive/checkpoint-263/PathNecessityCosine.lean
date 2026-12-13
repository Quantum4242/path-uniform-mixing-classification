import PathUAM.PathNecessityLinear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Algebra.Polynomial.Roots

/-! Coefficient recovery on the full cosine grid. Adding the two
endpoint rows (where every sine product is zero) makes the cosine
evaluation map injective. This avoids assuming a rank formula. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.Necessity
open Polynomial Polynomial.Chebyshev

def cosineNode (q : ℕ) (i a : Fin (q+1)) : ℝ :=
  Real.cos ((a.val:ℝ)*((i.val:ℝ)*Real.pi/q))

theorem node_injective (q : ℕ) :
    Function.Injective (fun i : Fin (q+1) => node q i.val) := by
  intro i j h
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with hij|hij|hij
  · exact ((ne_of_lt (node_lt (by have := j.isLt; omega) hij)) h.symm).elim
  · exact hij
  · exact ((ne_of_lt (node_lt (by have := i.isLt; omega) hij)) h).elim

theorem cosine_node_coefficients (q : ℕ) (c : Fin (q+1) → ℝ)
    (h : ∀ i : Fin (q+1), ∑ a, c a*cosineNode q i a=0) :
    ∀ a,c a=0 := by
  classical
  let f : Fin (q+1) → ℝ[X] := fun a => T ℝ (a.val:ℤ)
  let P : ℝ[X] := ∑ a, c a • f a
  have hd : P.natDegree≤q := by
    unfold P
    apply natDegree_sum_le_of_forall_le
    intro a _
    apply (natDegree_smul_le _ _).trans
    simpa [f,natDegree_T] using (show a.val≤q by have := a.isLt; omega)
  have he (i : Fin (q+1)) : P.eval (node q i.val)=0 := by
    unfold P
    simpa [Polynomial.eval_finsetSum, f, node, cosineNode, T_real_cos] using h i
  have hz : P=0 :=
    eq_zero_of_natDegree_lt_card_of_eval_eq_zero P (node_injective q) he
      (by simpa using Nat.lt_succ_of_le hd)
  have hind : LinearIndependent ℝ f := by
    exact (chebyshevTSequence ℝ).linearIndependent.comp
      (fun a : Fin (q+1) => a.val) Fin.val_injective
  exact Fintype.linearIndependent_iff.mp hind c hz

theorem cosine_tensor_coefficients (q : ℕ) (C : Fin (q+1) → Fin (q+1) → ℝ)
    (h : ∀ i j : Fin (q+1), ∑ a,∑ b, C a b*cosineNode q i a*cosineNode q j b=0) :
    ∀ a b,C a b=0 := by
  have hrow (j a : Fin (q+1)) : ∑ b,C a b*cosineNode q j b=0 := by
    refine cosine_node_coefficients q (fun a => ∑ b,C a b*cosineNode q j b) ?_ a
    intro i
    simp_rw [Finset.sum_mul]
    simpa only [mul_assoc,mul_comm,mul_left_comm] using h i j
  intro a b
  exact cosine_node_coefficients q (C a) (fun j => hrow j a) b

/-- A weighted collection of cosine differences contributes a graph
Laplacian to the recovered coefficient matrix. Its off-diagonal entry
at a given edge recovers exactly that edge weight. -/
def incidence {n : ℕ} (a b i : Fin n) : ℝ :=
  (if i=a then 1 else 0)-(if i=b then 1 else 0)

theorem incidence_offdiag {n : ℕ} (a b i j : Fin n) (hab : a<b) (hij : i<j) :
    incidence a b i*incidence a b j = if a=i ∧ b=j then -1 else 0 := by
  classical
  unfold incidence
  split_ifs <;> simp_all <;> grind

theorem laplacian_edge_recovery {n : ℕ}
    (w : {e : Fin n × Fin n // e.1<e.2} → ℝ)
    (i j : Fin n) (hij : i<j) :
    (∑ e, w e*incidence e.val.1 e.val.2 i*incidence e.val.1 e.val.2 j)
      = -w ⟨(i,j),hij⟩ := by
  classical
  simp_rw [mul_assoc,incidence_offdiag _ _ _ _ (Subtype.property _) hij]
  rw [Finset.sum_eq_single (⟨(i,j),hij⟩ : {e : Fin n × Fin n // e.1<e.2})]
  · simp
  · intro e _ he
    have h : ¬(e.val.1=i ∧ e.val.2=j) := by
      rintro ⟨h1,h2⟩
      apply he
      apply Subtype.ext
      exact Prod.ext h1 h2
    simp [h]
  · simp

end PathUAM.Necessity
#print axioms PathUAM.Necessity.node_injective
#print axioms PathUAM.Necessity.cosine_node_coefficients
#print axioms PathUAM.Necessity.cosine_tensor_coefficients
#print axioms PathUAM.Necessity.incidence_offdiag
#print axioms PathUAM.Necessity.laplacian_edge_recovery
