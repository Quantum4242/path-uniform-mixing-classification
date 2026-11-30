import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

namespace PathUAM.MixedConductor

/-- Relative degree when the two conductor factors are coprime. -/
theorem coprime_tower_degree (m n : ℕ) [NeZero m] [NeZero n] [NeZero (m*n)]
    (h : m.Coprime n) (K L : Type*) [Field K] [Field L]
    [Algebra ℚ K] [Algebra ℚ L] [Algebra K L] [IsScalarTower ℚ K L]
    [IsCyclotomicExtension {m} ℚ K] [IsCyclotomicExtension {m*n} ℚ L] :
    Module.finrank K L = n.totient := by
  have hm := IsCyclotomicExtension.finrank K (Polynomial.cyclotomic.irreducible_rat (NeZero.pos m))
  have hmn := IsCyclotomicExtension.finrank L (Polynomial.cyclotomic.irreducible_rat (NeZero.pos (m*n)))
  have ht := Module.finrank_mul_finrank ℚ K L
  rw [hm, hmn, Nat.totient_mul h] at ht
  exact Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr (NeZero.pos m)) ht

theorem tower_degree_385 (K L : Type*) [Field K] [Field L] [Algebra ℚ K]
    [Algebra ℚ L] [Algebra K L] [IsScalarTower ℚ K L]
    [IsCyclotomicExtension {35} ℚ K] [IsCyclotomicExtension {385} ℚ L] :
    Module.finrank K L = 10 := by
  exact (coprime_tower_degree 35 11 (by decide) K L).trans (Nat.totient_prime (by decide : Nat.Prime 11))

end PathUAM.MixedConductor
#print axioms PathUAM.MixedConductor.coprime_tower_degree
#print axioms PathUAM.MixedConductor.tower_degree_385
