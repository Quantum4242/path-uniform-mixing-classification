import PathUAM.PathEvenFreeCoverage

/-! The exceptional q=6 spectrum has singleton parity sectors, so the
existing parity splitting theorem proves independence without irrationality
or additional cyclotomic computations. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.Classification
open EvenParity

set_option maxHeartbeats 2000000 in
theorem even_energy_pos (m : ℕ) (i : Fin m) : 0 < energy m i := by
  have hiN : i.val+1≤m := by have := i.isLt; omega
  have hi : (i.val:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast hiN
  rw [EvenParity.energy,Spectrum.value]
  apply mul_pos (by norm_num)
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · apply lt_of_lt_of_le (by linarith only [Real.pi_pos] : -(Real.pi/2)<0)
    unfold Spectrum.angle
    positivity
  · simp only [Spectrum.angle,EvenSpectrum.positive,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat,Nat.cast_one]
    apply (div_lt_iff₀ (by positivity)).2
    have h := mul_le_mul_of_nonneg_right hi Real.pi_pos.le
    nlinarith only [h,Real.pi_pos]

theorem q6_relation_free (c : Fin 2 → ℤ)
    (hz : Phase.freq (energy 2) c=0) : c=0 := by
  obtain ⟨h0,h1⟩ := (relation_split 2 c).mp hz
  have h0' : (c 1:ℝ)*energy 2 1=0 := by
    simpa [Phase.freq,mask,Fin.sum_univ_two] using h0
  have h1' : (c 0:ℝ)*energy 2 0=0 := by
    simpa [Phase.freq,mask,Fin.sum_univ_two] using h1
  have hc0 : c 0=0 := by
    exact_mod_cast (mul_eq_zero.mp h1').resolve_right (ne_of_gt (even_energy_pos 2 0))
  have hc1 : c 1=0 := by
    exact_mod_cast (mul_eq_zero.mp h0').resolve_right (ne_of_gt (even_energy_pos 2 1))
  funext i
  fin_cases i
  · exact hc0
  · exact hc1

theorem small_even_relation_free (m : ℕ) (hm : 1≤m) (hsmall : m≤3)
    (c : Fin m → ℤ) (hw : OddMoments.weight c≤10)
    (hz : Phase.freq (energy m) c=0) : c=0 := by
  have h : m=1 ∨ m=2 ∨ m=3 := by omega
  rcases h with rfl|rfl|rfl
  · exact even_relation_free_of_small_prime_exclusion 1 (by decide)
      (by decide) (by decide) c hw hz
  · exact q6_relation_free c hz
  · exact even_relation_free_of_small_prime_exclusion 3 (by decide)
      (by decide) (by decide) c hw hz

end PathUAM.Classification
#print axioms PathUAM.Classification.even_energy_pos
#print axioms PathUAM.Classification.q6_relation_free
#print axioms PathUAM.Classification.small_even_relation_free
