import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! Rational polynomial relations at a primitive root. This is a bridge to
DP Common reduction, Part I §3 and Part III §4. It does not assert a bound
on the conductor of a minimal relation. -/
namespace PathUAM.CyclotomicKernel
open Polynomial
open scoped BigOperators

variable {K : Type*} [Field K] [CharZero K]

/-- The exact rational polynomial kernel, with no irreducibility hypothesis
    supplied by the caller. -/
theorem aeval_zero_iff (n : ℕ) (hn : 0 < n) {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (P : Polynomial ℚ) :
    aeval ζ P = 0 ↔ cyclotomic n ℚ ∣ P := by
  rw [cyclotomic_eq_minpoly_rat hζ hn]
  exact minpoly.dvd_iff.symm

/-- A nonzero vanishing polynomial cannot have degree below Euler's totient. -/
theorem degree_lower (n : ℕ) (hn : 0 < n) {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (P : Polynomial ℚ)
    (hP : P ≠ 0) (hzero : aeval ζ P = 0) :
    (n.totient : WithBot ℕ) ≤ P.degree := by
  have hd := minpoly.degree_le_of_ne_zero ℚ ζ hP hzero
  rw [← cyclotomic_eq_minpoly_rat hζ hn, degree_cyclotomic] at hd
  exact hd

/-- Finite signed integer arrays have exactly the rational polynomial kernel.
    The indexing is explicit: a coefficient at index i multiplies ζ^i. -/
theorem integer_array_iff (n m : ℕ) (hn : 0 < n) {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (a : Fin m → ℤ) :
    (∑ i : Fin m, (a i : K) * ζ ^ i.val) = 0 ↔
    cyclotomic n ℚ ∣ (∑ i : Fin m, C (a i : ℚ) * X ^ i.val) := by
  have h := aeval_zero_iff n hn hζ
    (∑ i : Fin m, C (a i : ℚ) * X ^ i.val)
  simpa using h

end PathUAM.CyclotomicKernel
#print axioms PathUAM.CyclotomicKernel.aeval_zero_iff
#print axioms PathUAM.CyclotomicKernel.degree_lower
#print axioms PathUAM.CyclotomicKernel.integer_array_iff
