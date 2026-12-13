import PathUAM.PathGridOddTransport
import PathUAM.PathZZZZZZZZZZZGeneralOddBudget
import PathUAM.PathZZZZZZQ25Mixing
import PathUAM.PathZZZZZZZZZZZZQ35Mixing

/-! Transport existing Part I exact error certificates to the prescribed
algebraic grid without recomputing the Fourier coefficients. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.GridPathReadout
open OddMoments FreeMoments GeneralOddBudget

theorem odd_grid_of_error (m : ℕ) (h3 : ¬3∣2*m+1)
    (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ ≠ 0)
    (T : ℝ) (hT : 0<T)
    (hbase : ∀ x : Target m, T*pathTarget m x=freeTrialCoeff m (code x))
    (hgap : |trialCoeff m 0-freeTrialCoeff m 0| +
      2*∑ x : Target m, |trialCoeff m (code x)-freeTrialCoeff m (code x)| <
      T-freeTrialCoeff m 0) :
    UniformGridMixing (2*m) (m^2+1) t0 δ := by
  apply odd_uniform_grid_of_trial_budget m h3 t0 δ hδ hd T hT
  have he (x : Target m) : |T*pathTarget m x-trialCoeff m (code x)| =
      |trialCoeff m (code x)-freeTrialCoeff m (code x)| := by
    rw [hbase,abs_sub_comm]
  simp_rw [he]
  have hm := le_abs_self (trialCoeff m 0-freeTrialCoeff m 0)
  linarith

theorem odd_grid_of_relation_cost (m : ℕ) (hm : 3≤m) (h3 : ¬3∣2*m+1)
    (S : Finset (Fin m → ℤ))
    (hS : ∀ v : Fin m → ℤ, weight v≤10 →
      (Phase.freq (energy m) v=0 ↔ v∈S))
    (hcost : (∑ c∈S.erase 0,relationCost m c)≤696)
    (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ ≠ 0) :
    UniformGridMixing (2*m) (m^2+1) t0 δ := by
  apply odd_grid_of_error m h3 t0 δ hδ hd (normalizer m)
    (normalizer_pos m hm) (normalizer_targets m hm)
  exact (total_error_le m S hS).trans_lt (hcost.trans_lt (normalizer_slack m hm))

theorem odd_grid_q25 (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ ≠ 0) :
    UniformGridMixing 24 (12^2+1) t0 δ := by
  apply odd_uniform_grid_of_trial_budget 12 (by decide) t0 δ hδ hd
    (190919/36) (by norm_num)
  have h := Q25.exact_margin
  linarith

theorem odd_grid_q35 (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ ≠ 0) :
    UniformGridMixing 34 (17^2+1) t0 δ := by
  apply odd_grid_of_error 17 (by decide) t0 δ hδ hd
    (normalizer 17) (normalizer_pos 17 (by decide))
    (normalizer_targets 17 (by decide))
  rw [Q35.exact_error]
  exact (show (31239432:ℝ)/83521 < 696 by norm_num).trans
    (normalizer_slack 17 (by decide))

end PathUAM.GridPathReadout
#print axioms PathUAM.GridPathReadout.odd_grid_of_error
#print axioms PathUAM.GridPathReadout.odd_grid_of_relation_cost
#print axioms PathUAM.GridPathReadout.odd_grid_q25
#print axioms PathUAM.GridPathReadout.odd_grid_q35
