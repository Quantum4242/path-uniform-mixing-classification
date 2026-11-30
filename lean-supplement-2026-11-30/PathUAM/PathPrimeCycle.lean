import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.Ring

/-! Prime-order blocks, using the prime-root relation theorem already proved
in Mathlib v4.36.0. The shifted statement applies to actual powers in a
cyclic group, not just an abstract additive array. -/
namespace PathUAM.PrimeCycle
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

/-- A prime-order coset in the powers of a primitive root has only constant
    integer relations (including the zero relation). -/
theorem shifted_cycle_iff (q p d r : ℕ) (hq : 0 < q) (hp : p.Prime)
    (hqd : q = d * p) {ζ : K} (hζ : IsPrimitiveRoot ζ q)
    (a : Fin p → ℤ) :
    (∑ i : Fin p, (a i : K) * ζ ^ (r + d * i.val)) = 0 ↔
      ∀ i j : Fin p, a i = a j := by
  have hprim : IsPrimitiveRoot (ζ ^ d) p := IsPrimitiveRoot.pow hq hζ hqd
  have hne : ζ ^ r ≠ 0 := pow_ne_zero r (hζ.ne_zero (Nat.ne_of_gt hq))
  have hfactor :
      (∑ i : Fin p, (a i : K) * ζ ^ (r + d * i.val)) =
        ζ ^ r * (∑ i : Fin p, (a i : K) * (ζ ^ d) ^ i.val) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add, pow_mul]
    ring
  rw [hfactor, mul_eq_zero]
  simp only [hne, false_or]
  exact IsPrimitiveRoot.sum_eq_zero_iff_forall_eq_int hp hprim a

/-- A vanishing relation in a prime coset that omits any position is zero. -/
theorem omitted_position_zero (q p d r : ℕ) (hq : 0 < q) (hp : p.Prime)
    (hqd : q = d * p) {ζ : K} (hζ : IsPrimitiveRoot ζ q)
    (a : Fin p → ℤ) (j : Fin p) (hj : a j = 0)
    (hzero : (∑ i : Fin p, (a i : K) * ζ ^ (r + d * i.val)) = 0) :
    ∀ i, a i = 0 := by
  have h := (shifted_cycle_iff q p d r hq hp hqd hζ a).mp hzero
  intro i
  exact (h i j).trans hj

/-- Every nonzero prime-coset relation uses every position, with the same
    nonzero coefficient. -/
theorem nonzero_full_cycle (q p d r : ℕ) (hq : 0 < q) (hp : p.Prime)
    (hqd : q = d * p) {ζ : K} (hζ : IsPrimitiveRoot ζ q)
    (a : Fin p → ℤ) (j : Fin p) (hj : a j ≠ 0)
    (hzero : (∑ i : Fin p, (a i : K) * ζ ^ (r + d * i.val)) = 0) :
    ∃ c : ℤ, c ≠ 0 ∧ ∀ i, a i = c := by
  exact ⟨a j, hj, fun i => (shifted_cycle_iff q p d r hq hp hqd hζ a).mp hzero i j⟩

/-- In a prime-order group, a zero coefficient at the origin rules out
    every nonzero rational/integer root relation, without a shortness bound. -/
theorem prime_origin_zero (p : ℕ) (hp : p.Prime) {ζ : K}
    (hζ : IsPrimitiveRoot ζ p) (a : Fin p → ℤ) (j : Fin p)
    (hj : a j = 0) (hzero : (∑ i : Fin p, (a i : K) * ζ ^ i.val) = 0) :
    ∀ i, a i = 0 := by
  have h := (IsPrimitiveRoot.sum_eq_zero_iff_forall_eq_int hp hζ a).mp hzero
  intro i
  exact (h i j).trans hj

end PathUAM.PrimeCycle
#print axioms PathUAM.PrimeCycle.shifted_cycle_iff
#print axioms PathUAM.PrimeCycle.omitted_position_zero
#print axioms PathUAM.PrimeCycle.nonzero_full_cycle
#print axioms PathUAM.PrimeCycle.prime_origin_zero
