import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Lean.Elab.Tactic.Omega

/-! Arithmetic consequences of the Conway–Jones support inequality in DP
Part I §3.1 and Part III §4.1. The support inequality itself is not proved
in this module. Inputs are sorted distinct prime factors, at least five.
For four or more factors, the first four already violate the budget. -/
namespace PathUAM.ConductorBudget

lemma prime_choices (p : ℕ) (hp : p.Prime) (hl : 5 ≤ p) (hu : p ≤ 17) :
    p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 := by
  interval_cases p <;> norm_num at hp <;> norm_num

/-- Two prime factors: all possible sorted pairs, hence their products. -/
theorem two_prime_pairs (p r : ℕ) (hp : p.Prime) (hr : r.Prime)
    (h5 : 5 ≤ p) (hlt : p < r) (hbudget : p + r ≤ 22) :
    (p = 5 ∧ r = 7) ∨ (p = 5 ∧ r = 11) ∨
    (p = 5 ∧ r = 13) ∨ (p = 5 ∧ r = 17) ∨
    (p = 7 ∧ r = 11) ∨ (p = 7 ∧ r = 13) := by
  have hpc := prime_choices p hp h5 (by omega)
  have hrc := prime_choices r hr (by omega) (by omega)
  omega

theorem two_prime_products (p r : ℕ) (hp : p.Prime) (hr : r.Prime)
    (h5 : 5 ≤ p) (hlt : p < r) (hbudget : p + r ≤ 22) :
    p*r = 35 ∨ p*r = 55 ∨ p*r = 65 ∨ p*r = 85 ∨
    p*r = 77 ∨ p*r = 91 := by
  rcases two_prime_pairs p r hp hr h5 hlt hbudget with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num

/-- Three prime factors: the sole possible product is 385. -/
theorem three_prime_factors (p r s : ℕ) (hp : p.Prime) (hr : r.Prime) (hs : s.Prime)
    (h5 : 5 ≤ p) (hpr : p < r) (hrs : r < s) (hbudget : p+r+s ≤ 24) :
    p = 5 ∧ r = 7 ∧ s = 11 := by
  have hpc := prime_choices p hp h5 (by omega)
  have hrc := prime_choices r hr (by omega) (by omega)
  have hsc := prime_choices s hs (by omega) (by omega)
  omega

theorem three_prime_product (p r s : ℕ) (hp : p.Prime) (hr : r.Prime) (hs : s.Prime)
    (h5 : 5 ≤ p) (hpr : p < r) (hrs : r < s) (hbudget : p+r+s ≤ 24) :
    p*r*s = 385 := by
  obtain ⟨rfl,rfl,rfl⟩ := three_prime_factors p r s hp hr hs h5 hpr hrs hbudget
  norm_num

/-- The first four distinct sorted primes >= 5 have sum > 26. The
conclusion excludes >=4 factors once remaining (prime-2) terms are nonnegative. -/
theorem four_prime_exclusion (p r s t : ℕ) (hr : r.Prime)
    (h5 : 5 ≤ p) (hpr : p < r) (hrs : r < s) (hst : s < t) :
    26 < p+r+s+t := by
  by_contra h
  have he : r = 6 := by omega
  subst r
  norm_num at hr

#print axioms prime_choices
#print axioms two_prime_pairs
#print axioms two_prime_products
#print axioms three_prime_factors
#print axioms three_prime_product
#print axioms four_prime_exclusion
end PathUAM.ConductorBudget
