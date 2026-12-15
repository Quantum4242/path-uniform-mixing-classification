import Mathlib
open scoped BigOperators Polynomial

namespace CP436Prototype

/-- Evaluating a polynomial certificate commutes with one weighted recurrence step. -/
theorem eval_step {ι : Type*} (n : ℤ) (s : Finset ι)
    (c : Polynomial ℤ) (a v : ι → Polynomial ℤ) :
    Polynomial.eval n (c + ∑ i ∈ s, a i * v i) =
      Polynomial.eval n c + ∑ i ∈ s, Polynomial.eval n (a i) * Polynomial.eval n (v i) := by
  classical
  rw [Polynomial.eval_add]
  congr 1
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi, Polynomial.eval_add, Polynomial.eval_mul, ih]

/-- A recurrence certificate is uniquely determined by lower-rank children.
The local recurrence and dependency decrease are explicit obligations. -/
theorem ranked_sound {S : Type*} (rank : S → ℕ) (children : S → Finset S)
    (step : S → (S → ℤ) → ℤ) (actual cert : S → ℤ)
    (decreases : ∀ s t, t ∈ children s → rank t < rank s)
    (locality : ∀ s f g, (∀ t ∈ children s, f t = g t) → step s f = step s g)
    (ha : ∀ s, actual s = step s actual)
    (hc : ∀ s, cert s = step s cert) (s : S) : actual s = cert s := by
  refine (measure rank).wf.induction (C := fun x => actual x = cert x) s ?_
  intro x ih
  calc
    actual x = step x actual := ha x
    _ = step x cert := by
      apply locality
      intro t ht
      exact ih t (decreases x t ht)
    _ = cert x := (hc x).symm

/-- Discarding terms outside a verified support does not change a sum. -/
theorem sparse_sum {ι R : Type*} [AddCommMonoid R]
    (s t : Finset ι) (f : ι → R) (hsub : t ⊆ s)
    (hzero : ∀ i ∈ s, i ∉ t → f i = 0) :
    (∑ i ∈ s, f i) = ∑ i ∈ t, f i := by
  classical
  symm
  exact Finset.sum_subset hsub hzero

end CP436Prototype
#print axioms CP436Prototype.eval_step
#print axioms CP436Prototype.ranked_sound
#print axioms CP436Prototype.sparse_sum
