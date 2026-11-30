import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.Ring

/-! Exact antipodal projection for primitive (2q)-th roots. This addresses
DP Common reduction and Part III §4. It does not prove that projection is
injective on a particular spectral support; nor the conductor bound. -/
namespace PathUAM.Antipodal
open scoped BigOperators
variable {K : Type*} [Field K]

/-- The half-turn of a primitive even-order root is minus one. -/
theorem half_turn (q : ℕ) (hq : 0 < q) {ζ : K}
    (hζ : IsPrimitiveRoot ζ (q * 2)) : ζ ^ q = -1 := by
  have hp : IsPrimitiveRoot (ζ ^ q) 2 :=
    IsPrimitiveRoot.pow (Nat.mul_pos hq (by decide)) hζ rfl
  exact hp.eq_neg_one_of_two_right

/-- Opposite representatives have opposite complex values. -/
theorem shifted_power (q r : ℕ) (hq : 0 < q) {ζ : K}
    (hζ : IsPrimitiveRoot ζ (q * 2)) : ζ ^ (r + q) = -(ζ ^ r) := by
  rw [pow_add, half_turn q hq hζ, mul_neg_one]

/-- Combine integer coefficients at antipodal representatives. -/
theorem fold_pair (q r : ℕ) (hq : 0 < q) {ζ : K}
    (hζ : IsPrimitiveRoot ζ (q * 2)) (a b : ℤ) :
    (a : K) * ζ ^ r + (b : K) * ζ ^ (r + q) =
      ((a - b : ℤ) : K) * ζ ^ r := by
  rw [shifted_power q r hq hζ, Int.cast_sub]
  ring

/-- Projection preserves the exact evaluation of the entire signed array. -/
theorem fold_array (q : ℕ) (hq : 0 < q) {ζ : K}
    (hζ : IsPrimitiveRoot ζ (q * 2)) (a b : Fin q → ℤ) :
    (∑ i : Fin q, ((a i : K) * ζ ^ i.val + (b i : K) * ζ ^ (i.val + q))) =
      ∑ i : Fin q, ((a i - b i : ℤ) : K) * ζ ^ i.val := by
  apply Finset.sum_congr rfl
  intro i _
  exact fold_pair q i.val hq hζ (a i) (b i)

end PathUAM.Antipodal
#print axioms PathUAM.Antipodal.half_turn
#print axioms PathUAM.Antipodal.shifted_power
#print axioms PathUAM.Antipodal.fold_pair
#print axioms PathUAM.Antipodal.fold_array
