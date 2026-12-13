import PathUAM.PathLindemannBasic
import PathUAM.PathPhaseHaar
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! The arithmetic part of the prescribed algebraic time grid argument
in DP's final section. Density itself is a separate obligation. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.GridArithmetic

theorem algebraic_freq {m : ℕ} (a : Fin m → ℝ)
    (ha : ∀ i, IsAlgebraic ℤ (a i)) (v : Fin m → ℤ) :
    IsAlgebraic ℤ (Phase.freq a v) := by
  classical
  unfold Phase.freq
  have hs (s : Finset (Fin m)) :
      IsAlgebraic ℤ (∑ i ∈ s, (v i : ℝ) * a i) := by
    induction s using Finset.induction_on with
    | empty => simpa using (isAlgebraic_zero : IsAlgebraic ℤ (0 : ℝ))
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact ((isAlgebraic_intCast (R := ℤ) (v i)).mul (ha i)).add ih
  exact hs Finset.univ

/-- A nonzero integer multiple of two pi cannot be algebraic. -/
theorem period_no_alias (x : ℝ) (hx : IsAlgebraic ℤ x) (k : ℤ)
    (h : x = (k : ℝ) * (2 * Real.pi)) : x = 0 := by
  by_cases hk : k = 0
  · simpa [hk] using h
  · exfalso
    have hn : ((k : ℝ) * 2) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hk) (by norm_num)
    have ha : IsAlgebraic ℤ ((k : ℝ) * 2) :=
      (isAlgebraic_intCast (R := ℤ) k).mul
        (by simpa using (isAlgebraic_intCast (R := ℤ) (A := ℝ) 2))
    have hp : IsAlgebraic ℤ (((k : ℝ) * 2) * Real.pi) := by
      rw [mul_assoc, ← h]
      exact hx
    exact Real.transcendental_pi
      (IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hn) ha hp)

/-- On an algebraic nonzero time step, no nonzero algebraic frequency
can become a trivial circle character. -/
theorem step_exp_eq_one_iff (δ f : ℝ) (hδ : IsAlgebraic ℤ δ)
    (hf : IsAlgebraic ℤ f) (hd : δ ≠ 0) :
    Circle.exp (δ * f) = 1 ↔ f = 0 := by
  constructor
  · intro h
    have hc := congrArg (fun z : Circle => (z : ℂ)) h
    rw [Circle.coe_exp, Circle.coe_one] at hc
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hc
    have hr : δ * f = (k : ℝ) * (2 * Real.pi) := by
      have hh := congrArg Complex.im hk
      simpa [Complex.mul_im] using hh
    exact (mul_eq_zero.mp (period_no_alias (δ*f) (hδ.mul hf) k hr)).resolve_left hd
  · rintro rfl
    simp

theorem step_character_iff {m : ℕ} (a : Fin m → ℝ)
    (ha : ∀ i, IsAlgebraic ℤ (a i)) (v : Fin m → ℤ)
    (δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ ≠ 0) :
    Phase.char v (fun i => Circle.exp (δ * a i)) = 1 ↔ Phase.freq a v = 0 := by
  rw [Phase.on_flow]
  exact step_exp_eq_one_iff δ _ hδ (algebraic_freq a ha v) hd

end PathUAM.GridArithmetic
#print axioms PathUAM.GridArithmetic.algebraic_freq
#print axioms PathUAM.GridArithmetic.period_no_alias
#print axioms PathUAM.GridArithmetic.step_exp_eq_one_iff
#print axioms PathUAM.GridArithmetic.step_character_iff
