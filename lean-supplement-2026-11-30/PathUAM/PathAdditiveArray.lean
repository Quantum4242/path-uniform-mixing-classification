import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-! DP Part I §3.3 / Part III §4.3: algebraic rectangle identity and
exclusion of a single nonzero intersection in an additive array. The
representation of a cyclotomic kernel as additive arrays is not assumed
as a global axiom and is not proved here. -/
namespace PathUAM.AdditiveArray

variable {I J : Type*}

def entry (a : I → ℤ) (b : J → ℤ) (i : I) (j : J) : ℤ := a i + b j

theorem rectangle (a : I → ℤ) (b : J → ℤ) (i k : I) (j l : J) :
    entry a b i j + entry a b k l = entry a b i l + entry a b k j := by
  unfold entry
  omega

/-- Three zero corners force the fourth to vanish. -/
theorem fourth_zero (a : I → ℤ) (b : J → ℤ) (i k : I) (j l : J)
    (h1 : entry a b i l = 0) (h2 : entry a b k j = 0)
    (h3 : entry a b k l = 0) : entry a b i j = 0 := by
  have h := rectangle a b i k j l
  omega

/-- On selected rows and columns, each with at least two indices, at most
one nonzero cell implies every cell is zero. -/
theorem at_most_one_implies_zero (a : I → ℤ) (b : J → ℤ)
    (R : I → Prop) (C : J → Prop)
    (hR : ∀ i, R i → ∃ k, R k ∧ k ≠ i)
    (hC : ∀ j, C j → ∃ l, C l ∧ l ≠ j)
    (hone : ∀ i j k l, R i → C j → R k → C l →
      entry a b i j ≠ 0 → entry a b k l ≠ 0 → i = k ∧ j = l) :
    ∀ i j, R i → C j → entry a b i j = 0 := by
  intro i j hi hj
  by_contra h
  obtain ⟨k, hk, hki⟩ := hR i hi
  obtain ⟨l, hl, hlj⟩ := hC j hj
  have h1 : entry a b i l = 0 := by
    by_contra hn
    exact hlj (hone i j i l hi hj hi hl h hn).2.symm
  have h2 : entry a b k j = 0 := by
    by_contra hn
    exact hki (hone i j k j hi hj hk hj h hn).1.symm
  have h3 : entry a b k l = 0 := by
    by_contra hn
    exact hki (hone i j k l hi hj hk hl h hn).1.symm
  exact h (fourth_zero a b i k j l h1 h2 h3)

/-- If all selected intersections vanish, selected axes have constant and
opposite values, as soon as both selected sets are nonempty. -/
theorem constant_opposite_axes (a : I → ℤ) (b : J → ℤ)
    (R : I → Prop) (C : J → Prop) (i0 : I) (j0 : J)
    (hi : R i0) (hj : C j0)
    (hz : ∀ i j, R i → C j → entry a b i j = 0) :
    (∀ i, R i → a i = a i0) ∧ (∀ j, C j → b j = -a i0) := by
  have h0 := hz i0 j0 hi hj
  unfold entry at h0
  constructor
  · intro i hir
    have h := hz i j0 hir hj
    unfold entry at h
    omega
  · intro j hjc
    have h := hz i0 j hi hjc
    unfold entry at h
    omega

#print axioms rectangle
#print axioms fourth_zero
#print axioms at_most_one_implies_zero
#print axioms constant_opposite_axes
end PathUAM.AdditiveArray
