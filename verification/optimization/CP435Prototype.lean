import Mathlib
open scoped BigOperators

namespace CP435Prototype

/-- The common block-error sum identity, independent of the sector and weights. -/
theorem sum_partition {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [AddCommMonoid R] (f : α → β) (w : α → R) :
    (∑ i : β, ∑ x : α, if f x = i then w x else 0) = ∑ x : α, w x := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (f x)]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

/-- Coverage and checked table entries suffice for all actually used keys. -/
theorem checked_on_used {K V : Type*} [DecidableEq K]
    (used keys : Finset K) (lookup value : K → V)
    (coverage : used ⊆ keys)
    (checked : ∀ k ∈ keys, lookup k = value k) :
    ∀ k ∈ used, lookup k = value k := by
  intro k hk
  exact checked k (coverage hk)

end CP435Prototype

#print axioms CP435Prototype.sum_partition
#print axioms CP435Prototype.checked_on_used
