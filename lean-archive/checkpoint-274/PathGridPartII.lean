import PathUAM.PathGridOddTransport
import PathUAM.PathGridSmallOdd
import PathUAM.PathZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZTripleQ9

/-! Part II grid transport. All strict bounds and count estimates are
the original Part II certificates, not independent numerical witnesses. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.GridPathReadout
open OddMoments

theorem triple_grid_of_positive_numerator (b : ℕ)
    (h5 : ¬5∣2*(3*b+1)+1) (h7 : ¬7∣2*(3*b+1)+1)
    (F : C(H (3*b+1),ℝ)) (T : ℝ) (hT : 0<T)
    (hpos : ∀ z, 0<Correction.numerator (expectation (3*b+1)) F moment T (pathTarget (3*b+1)) z)
    (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ≠0) :
    UniformGridMixing (2*(3*b+1)) ((3*b+1)^2+1) t0 δ := by
  let m := 3*b+1
  let L := expectation m
  let ρ := Correction.density L F moment T (pathTarget m)
  obtain ⟨hz,ho⟩ := TripleReadout.target_orthogonality b h5 h7
  have h1 : L 1=1 := by simp [L,expectation]
  have hm : L ρ=1 := Correction.density_mass L F moment T _ hT h1 hz
  have hM (x : Target m) : L (ρ*moment x)=pathTarget m x :=
    Correction.density_moment L F moment T _ hT hz ho x
  have hρ (z : H m) : 0<ρ z := by
    change 0<T⁻¹ * Correction.numerator L F moment T (pathTarget m) z
    exact mul_pos (inv_pos.mpr hT) (hpos z)
  exact odd_uniform_grid_of_density m t0 δ hδ hd ρ hρ hm hM

theorem triple_grid_of_trial_budget (b : ℕ)
    (h5 : ¬5∣2*(3*b+1)+1) (h7 : ¬7∣2*(3*b+1)+1)
    (T : ℝ) (hT : 0<T)
    (hgap : 2*∑ x : Target (3*b+1), |T*pathTarget (3*b+1) x-trialCoeff (3*b+1) (code x)| <
      T-trialCoeff (3*b+1) 0)
    (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ≠0) :
    UniformGridMixing (2*(3*b+1)) ((3*b+1)^2+1) t0 δ := by
  let m := 3*b+1
  let L := expectation m
  let F := trial m
  have hzero : @mode m 0=1 := by
    ext z
    change ((Phase.char 0 z.val : Circle) : ℂ).re=1
    simp [Phase.char]
  have hmass := trial_moment (m := m) 0
  rw [hzero,mul_one] at hmass
  have htrial (x : Target m) : L (F*moment x)=trialCoeff m (code x) := trial_moment _
  apply triple_grid_of_positive_numerator b h5 h7 F T hT _ t0 δ hδ hd
  intro z
  have hg : 2*∑ x : Target m, |T*pathTarget m x-L (F*moment x)| < T-L F := by
    simp_rw [htrial]
    rw [show L F=trialCoeff m 0 from hmass]
    exact hgap
  have hρ := Correction.density_positive L (ContinuousMap.evalCLM ℝ z).toLinearMap F moment T
    (pathTarget m) hT rfl (show 0≤F z by exact sq_nonneg _)
    (fun x => (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _)) hg
  change 0<T⁻¹ * Correction.numerator L F moment T (pathTarget m) z at hρ
  exact (mul_pos_iff_of_pos_left (inv_pos.mpr hT)).mp hρ

open TripleFinalBudget TripleErrorBudget TripleTargetCounts

theorem triple_grid_large (b : ℕ) (hb : 16≤b)
    (h5 : ¬5∣2*(3*b+1)+1) (h7 : ¬7∣2*(3*b+1)+1)
    (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ≠0) :
    UniformGridMixing (2*(3*b+1)) ((3*b+1)^2+1) t0 δ := by
  obtain ⟨hU,hW⟩ := target_counts b (by omega) h5 h7
  apply triple_grid_of_trial_budget b h5 h7 (normalizer b) (normalizer_pos b (by omega)) _ t0 δ hδ hd
  rw [error_decomposition,physical_mass b (by omega) h5 h7]
  have hdif := difference_bound_of_counts b (by omega) h5 h7 hU hW
  have ho := extra_slack b hb (ordinaryError b) (TripleCountCodes.ordinary_bound b h5 h7)
  have hs := slack_identity b
  change ordinaryError b < Positivity.oddSlack (b:ℝ)/((3*b+1:ℕ):ℝ)^4 at ho
  change normalizer b-mass b-baseError b = Positivity.oddSlack (b:ℝ)/((3*b+1:ℕ):ℝ)^4 at hs
  linarith only [hdif,ho,hs]

theorem triple_grid_without_extra (b : ℕ) (hb : 4≤b)
    (h5 : ¬5∣2*(3*b+1)+1) (h7 : ¬7∣2*(3*b+1)+1)
    (h11 : ¬11∣2*(3*b+1)+1) (h13 : ¬13∣2*(3*b+1)+1)
    (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ≠0) :
    UniformGridMixing (2*(3*b+1)) ((3*b+1)^2+1) t0 δ := by
  obtain ⟨hU,hW⟩ := target_counts b hb h5 h7
  apply triple_grid_of_trial_budget b h5 h7 (normalizer b) (normalizer_pos b hb) _ t0 δ hδ hd
  rw [error_decomposition,physical_mass b (by omega) h5 h7,
    ordinary_zero_without_extra b h5 h7 h11 h13,add_zero]
  have hdif := difference_bound_of_counts b hb h5 h7 hU hW
  have hB : (4:ℝ)≤b := by exact_mod_cast hb
  have hs := slack_identity b
  change normalizer b-mass b-baseError b = Positivity.oddSlack (b:ℝ)/((3*b+1:ℕ):ℝ)^4 at hs
  have hp := div_pos (Positivity.odd_three_base (b:ℝ) hB)
    (show 0<((3*b+1:ℕ):ℝ)^4 by positivity)
  linarith only [hdif,hs,hp]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem triple_grid_q9 (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ≠0) :
    UniformGridMixing 8 (4^2+1) t0 δ := by
  obtain ⟨T,hT,hgap⟩ := FreeMoments.independent_budget 4 (by decide)
  have htarget (x : Target 4) : trialCoeff 4 (code x) = LargePrimeGap.freeTrialCoeff 4 (code x) := by
    apply TripleQ9.trial_eq_free _ (code_weight x)
    rcases OddSupport.charge_code x with h|h <;> rw [h] <;> norm_num
  have hzero : trialCoeff 4 0 = LargePrimeGap.freeTrialCoeff 4 0 := by
    apply TripleQ9.trial_eq_free <;> simp [weight,FreeMoments.charge]
  apply triple_grid_of_trial_budget 1 (by decide) (by decide) T hT _ t0 δ hδ hd
  change 2*∑ x : Target 4, |T*pathTarget 4 x-trialCoeff 4 (code x)| < T-trialCoeff 4 0
  simp_rw [htarget,hzero]
  exact hgap

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem triple_grid_q39 (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ≠0) :
    UniformGridMixing 38 (19^2+1) t0 δ := by
  have h5 : ¬5∣2*(3*6+1)+1 := by decide
  have h7 : ¬7∣2*(3*6+1)+1 := by decide
  obtain ⟨hU,hW⟩ := target_counts 6 (by decide) h5 h7
  apply triple_grid_of_trial_budget 6 h5 h7 (normalizer 6) (normalizer_pos 6 (by decide)) _ t0 δ hδ hd
  rw [error_decomposition,physical_mass 6 (by decide) h5 h7]
  have hdif := difference_bound_of_counts 6 (by decide) h5 h7 hU hW
  have hs : normalizer 6-mass 6-baseError 6=(43992161:ℝ)/130321 := by
    rw [slack_identity]
    change Positivity.oddSlack (6:ℝ)/(19:ℝ)^4=(43992161:ℝ)/130321
    norm_num [Positivity.oddSlack]
  linarith [TripleQ39.ordinary_bound]

theorem triple_grid_q33 (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ≠0) :
    UniformGridMixing 32 (16^2+1) t0 δ :=
  triple_grid_of_positive_numerator 5 (by decide) (by decide) (trial 16)
    (normalizer 5) (normalizer_pos 5 (by decide)) TripleQ33Readout.numerator_pos t0 δ hδ hd

theorem odd_grid_partII (b : ℕ) (h5 : ¬5∣2*(3*b+1)+1) (h7 : ¬7∣2*(3*b+1)+1)
    (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ≠0) :
    UniformGridMixing (2*(3*b+1)) ((3*b+1)^2+1) t0 δ := by
  by_cases hb : 4≤b
  · by_cases h33 : b=5
    · subst b
      exact triple_grid_q33 t0 δ hδ hd
    · by_cases h39 : b=6
      · subst b
        exact triple_grid_q39 t0 δ hδ hd
      · by_cases hl : 16≤b
        · exact triple_grid_large b hl h5 h7 t0 δ hδ hd
        · apply triple_grid_without_extra b hb h5 h7 _ _ t0 δ hδ hd
          · rintro ⟨k,hk⟩
            omega
          · rintro ⟨k,hk⟩
            omega
  · have hs : b=0 ∨ b=1 ∨ b=2 ∨ b=3 := by omega
    rcases hs with rfl|rfl|rfl|rfl
    · exact odd_uniform_grid_two t0 δ hδ hd
    · exact triple_grid_q9 t0 δ hδ hd
    · exact (h5 (by decide)).elim
    · exact (h7 (by decide)).elim

end PathUAM.GridPathReadout
#print axioms PathUAM.GridPathReadout.triple_grid_of_positive_numerator
#print axioms PathUAM.GridPathReadout.triple_grid_of_trial_budget
#print axioms PathUAM.GridPathReadout.triple_grid_large
#print axioms PathUAM.GridPathReadout.triple_grid_without_extra
#print axioms PathUAM.GridPathReadout.triple_grid_q9
#print axioms PathUAM.GridPathReadout.triple_grid_q39
#print axioms PathUAM.GridPathReadout.triple_grid_q33
#print axioms PathUAM.GridPathReadout.odd_grid_partII
