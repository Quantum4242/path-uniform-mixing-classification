import PathUAM.PathEvenCanonicalSector
import PathUAM.PathCyclotomicKernel

/-! DP III §6. Soundness of exact integer row witnesses and the
branch-and-bound used by the finite relation enumeration.
All 26 reconstruction matrices have integral pivots of denominator one.
The following universal lemmas are independent of the generated data.
The concrete matrix/energy and enumeration certificates remain to be checked. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenFinitePrune

theorem row_witness_sound {n k : ℕ} (M : Fin k → Fin n → ℤ)
    (row : Fin n → ℤ) (u : Fin k → ℤ) (scale : ℤ)
    (hs : scale≠0) (hrow : ∀ j, (∑ i, u i*M i j)=scale*row j)
    (c : Fin n → ℤ) (hM : ∀ i, (∑ j, M i j*c j)=0) :
    (∑ j, row j*c j)=0 := by
  have H : scale*(∑ j, row j*c j)=0 := by
    calc
      _ = ∑ j, (scale*row j)*c j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = ∑ j, ∑ i, (u i*M i j)*c j := by
        simp_rw [← hrow,Finset.sum_mul]
      _ = ∑ i, ∑ j, (u i*M i j)*c j := Finset.sum_comm
      _ = ∑ i, u i*(∑ j, M i j*c j) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = 0 := by simp [hM]
  exact (mul_eq_zero.mp H).resolve_left hs

/-- Integer row witnesses force the exact pivot reconstruction. -/
theorem reconstruction_of_witnesses {n k d r : ℕ}
    (M : Fin k → Fin n → ℤ) (free : Fin d → Fin n) (pivot : Fin r → Fin n)
    (A : Fin r → Fin d → ℤ) (E : Fin r → Fin k → ℤ)
    (scale : Fin r → ℤ)
    (hscale : ∀ i,scale i≠0)
    (hE : ∀ i j, (∑ l, E i l*M l j)=scale i*
      ((if j=pivot i then 1 else 0)-∑ l, if j=free l then A i l else 0))
    (c : Fin n → ℤ) (hM : ∀ i, (∑ j, M i j*c j)=0) :
    ∀ i,c (pivot i)=∑ j,A i j*c (free j) := by
  classical
  intro i
  have H := row_witness_sound M
    (fun j => (if j=pivot i then 1 else 0)-∑ l, if j=free l then A i l else 0)
    (E i) (scale i) (hscale i) (hE i) c hM
  have hfirst : (∑ j : Fin n, (if j=pivot i then (1:ℤ) else 0)*c j)=c (pivot i) := by
    simp [ite_mul]
  have hsecond : (∑ j : Fin n, (∑ l : Fin d, if j=free l then A i l else 0)*c j)=
      ∑ l : Fin d,A i l*c (free l) := by
    simp_rw [Finset.sum_mul,ite_mul,zero_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    simp
  simp only [sub_mul,Finset.sum_sub_distrib,hfirst,hsecond] at H
  exact sub_eq_zero.mp H

theorem natAbs_sum_le {ι : Type*} (S : Finset ι) (f : ι → ℤ) :
    (∑ j∈S,f j).natAbs≤∑ j∈S,(f j).natAbs := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem tail_bound {ι : Type*} (S : Finset ι) (a x : ι → ℤ)
    (B M : ℕ) (hx : (∑ j∈S,(x j).natAbs)≤B)
    (ha : ∀ j∈S,(a j).natAbs≤M) :
    (∑ j∈S,a j*x j).natAbs≤M*B := by
  calc
    _ ≤ ∑ j∈S,(a j*x j).natAbs := natAbs_sum_le S _
    _ ≤ ∑ j∈S,M*(x j).natAbs := by
      apply Finset.sum_le_sum
      intro j hj
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul_right _ (ha j hj)
    _ = M*(∑ j∈S,(x j).natAbs) := (Finset.mul_sum ..).symm
    _ ≤ M*B := Nat.mul_le_mul_left M hx

/-- A necessary lower bound on the absolute pivot values, after any
prefix of the free coordinates has been assigned. This is exactly the
pruning predicate used for the 26 integral reconstruction matrices. -/
theorem prune_lower_bound {ι : Type*} {r : ℕ}
    (S : Finset ι) (A : Fin r → ι → ℤ) (x : ι → ℤ)
    (partial pivot : Fin r → ℤ) (M : Fin r → ℕ) (B : ℕ)
    (hx : (∑ j∈S,(x j).natAbs)≤B)
    (ha : ∀ i j, j∈S → (A i j).natAbs≤M i)
    (hp : ∀ i,pivot i=partial i+∑ j∈S,A i j*x j) :
    (∑ i, (partial i).natAbs-B*M i)≤∑ i,(pivot i).natAbs := by
  apply Finset.sum_le_sum
  intro i _
  have ht := tail_bound S (A i) x B (M i) hx (ha i)
  have he : partial i=pivot i-(∑ j∈S,A i j*x j) := by
    rw [hp i]
    ring
  have h := Int.natAbs_sub_le (pivot i) (∑ j∈S,A i j*x j)
  rw [← he] at h
  rw [Nat.mul_comm B (M i)]
  omega

theorem prune_sound {ι : Type*} {r : ℕ}
    (S : Finset ι) (A : Fin r → ι → ℤ) (x : ι → ℤ)
    (partial pivot : Fin r → ℤ) (M : Fin r → ℕ) (B : ℕ)
    (hx : (∑ j∈S,(x j).natAbs)≤B)
    (ha : ∀ i j, j∈S → (A i j).natAbs≤M i)
    (hp : ∀ i,pivot i=partial i+∑ j∈S,A i j*x j)
    (hbudget : (∑ i,(pivot i).natAbs)≤B)
    (hprune : B<∑ i,(partial i).natAbs-B*M i) :
    False := by
  exact (not_lt_of_ge ((prune_lower_bound S A x partial pivot M B hx ha hp).trans hbudget)) hprune

/-- Reducing the physical energy columns to a power basis suffices to
identify the integer relation kernel. The hypotheses are the column
remainder identities and independence of the primitive-root powers. -/
theorem matrix_frequency_iff {n D : ℕ} (a : Fin n → ℝ)
    (M : Fin D → Fin n → ℤ) (z : ℂ)
    (hcol : ∀ j, (a j:ℂ)=∑ i,(M i j:ℂ)*z^i.val)
    (hind : ∀ v : Fin D → ℤ, (∑ i,(v i:ℂ)*z^i.val)=0 → v=0)
    (c : Fin n → ℤ) :
    Phase.freq a c=0 ↔ ∀ i,(∑ j,M i j*c j)=0 := by
  let v : Fin D → ℤ := fun i => ∑ j,M i j*c j
  have he : ((Phase.freq a c : ℝ):ℂ)=∑ i,(v i:ℂ)*z^i.val := by
    unfold Phase.freq
    push_cast
    simp_rw [hcol,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp only [v,Int.cast_sum,Int.cast_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  constructor
  · intro h
    have hv : v=0 := hind v (by rw [← he,h]; simp)
    intro i
    exact congrFun hv i
  · intro h
    apply Complex.ofReal_injective
    rw [he]
    simp [v,h]

end PathUAM.EvenFinitePrune
#print axioms PathUAM.EvenFinitePrune.row_witness_sound
#print axioms PathUAM.EvenFinitePrune.reconstruction_of_witnesses
#print axioms PathUAM.EvenFinitePrune.natAbs_sum_le
#print axioms PathUAM.EvenFinitePrune.tail_bound
#print axioms PathUAM.EvenFinitePrune.prune_lower_bound
#print axioms PathUAM.EvenFinitePrune.prune_sound
#print axioms PathUAM.EvenFinitePrune.matrix_frequency_iff
