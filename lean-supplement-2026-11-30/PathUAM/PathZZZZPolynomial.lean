import PathUAM.PathCyclotomicKernel
import PathUAM.PathZZZZOddReadout

noncomputable section
open MeasureTheory
open scoped BigOperators NNReal
namespace PathUAM.OddMoments
variable {m : ℕ}

def mode (v : Fin m → ℤ) : C(H m, ℝ) where
  toFun := Phase.cosine (energy m) v
  continuous_toFun := by
    have hc : Continuous (Phase.char v) := by unfold Phase.char; fun_prop
    exact Complex.continuous_re.comp (continuous_subtype_val.comp (hc.comp continuous_subtype_val))

def X (m : ℕ) : C(H m, ℝ) :=
  (m : ℝ)⁻¹ • ∑ i : Fin m, ∑ j : Fin m, mode (unit i - unit j)

theorem X_eq_normSq (z : H m) :
    X m z = Complex.normSq (∑ i, (z.val i : ℂ)) / m := by
  have hc (i : Fin m) : Phase.char (unit i) z.val = z.val i := by
    simp [Phase.char,unit]
  have h (i j : Fin m) : mode (unit i - unit j) z =
      ((z.val i : ℂ) * star (z.val j : ℂ)).re := by
    change ((Phase.char (unit i - unit j) z.val : Circle) : ℂ).re = _
    have hsub : Phase.char (unit i - unit j) z.val =
        Phase.char (unit i) z.val * (Phase.char (unit j) z.val)⁻¹ := by
      simp [Phase.char,sub_eq_add_neg,zpow_add,Finset.prod_mul_distrib,Finset.prod_inv_distrib]
    rw [hsub,hc,hc,Circle.coe_mul,Circle.coe_inv_eq_conj]
    rfl
  simp only [X,ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.sum_apply,h]
  rw [div_eq_inv_mul]
  congr 1
  conv_rhs => rw [← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj]
  simp [Finset.mul_sum,mul_comm]

private theorem product_mode (u v : Fin m → ℤ) :
    mode u * mode v = (1/2 : ℝ) • (mode (u+v) + mode (u-v)) := by
  ext z
  have hp : Phase.char (u+v) z.val = Phase.char u z.val * Phase.char v z.val := by
    simp [Phase.char,zpow_add,Finset.prod_mul_distrib]
  have hn : Phase.char (u-v) z.val = Phase.char u z.val * (Phase.char v z.val)⁻¹ := by
    simp [Phase.char,sub_eq_add_neg,zpow_add,Finset.prod_mul_distrib,Finset.prod_inv_distrib]
  change Phase.cosine _ u z * Phase.cosine _ v z =
    (1/2 : ℝ) * (Phase.cosine _ (u+v) z + Phase.cosine _ (u-v) z)
  simp only [Phase.cosine,hp,hn,Circle.coe_mul,Circle.coe_inv_eq_conj,
    Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

/-- Exact finite recursion over the true spectral relation lattice. -/
def coeff (m : ℕ) : ℕ → (Fin m → ℤ) → ℝ
  | 0, v => if Phase.freq (energy m) v = 0 then 1 else 0
  | k+1, v => (m:ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, (1/2:ℝ) *
      (coeff m k ((unit i - unit j)+v) + coeff m k ((unit i - unit j)-v))

theorem exact_power_moment (k : ℕ) (v : Fin m → ℤ) :
    expectation m ((X m)^k * mode v) = coeff m k v := by
  induction k generalizing v with
  | zero =>
    rw [pow_zero,one_mul]
    exact Phase.haar_cosine (energy m) v
  | succ k ih =>
    have h : X m * mode v = (m:ℝ)⁻¹ • ∑ i : Fin m, ∑ j : Fin m, (1/2 : ℝ) •
        (mode ((unit i-unit j)+v) + mode ((unit i-unit j)-v)) := by
      simp only [X,smul_mul_assoc,Finset.sum_mul,product_mode]
    rw [pow_succ,mul_assoc,h]
    simp only [Finset.mul_sum,mul_smul_comm,mul_add,map_smul,map_sum,map_add,smul_eq_mul,ih,coeff]

def trial (m : ℕ) : C(H m, ℝ) := (100 - 60 * X m + 7 * X m ^ 2)^2

def trialCoeff (m : ℕ) (v : Fin m → ℤ) : ℝ :=
  10000 * coeff m 0 v - 12000 * coeff m 1 v + 5000 * coeff m 2 v -
    840 * coeff m 3 v + 49 * coeff m 4 v

theorem trial_moment (v : Fin m → ℤ) :
    expectation m (trial m * mode v) = trialCoeff m v := by
  have h : trial m * mode v =
      (10000:ℝ) • (X m ^ 0 * mode v) - (12000:ℝ) • (X m ^ 1 * mode v) +
      (5000:ℝ) • (X m ^ 2 * mode v) - (840:ℝ) • (X m ^ 3 * mode v) +
      (49:ℝ) • (X m ^ 4 * mode v) := by
    ext z
    change (100 - 60 * X m z + 7 * X m z ^ 2)^2 * mode v z = _
    simp only [ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.smul_apply,
      ContinuousMap.mul_apply,ContinuousMap.pow_apply,smul_eq_mul]
    ring
  rw [h]
  simp only [map_sub,map_add,map_smul,smul_eq_mul,exact_power_moment,trialCoeff]

/-- A finite relation-count inequality suffices for the complete odd path moment vector. -/
theorem path_moments_of_trial_budget (m : ℕ) (h3 : ¬ 3 ∣ 2*m+1)
    (T : ℝ) (hT : 0 < T)
    (gap : 2 * ∑ x, |T * pathTarget m x - trialCoeff m (code x)| < T - trialCoeff m 0) :
    ∃ (k : ℕ) (t : Fin k → ℝ) (w : Fin k → ℝ≥0),
      (∑ i, w i) = 1 ∧ ∀ x, ∑ i, (w i : ℝ) *
        Real.cos (t i * Phase.freq (energy m) (code x)) = pathTarget m x := by
  have h0 : @mode m 0 = 1 := by
    ext z
    change ((Phase.char 0 z.val : Circle) : ℂ).re = 1
    simp [Phase.char]
  have mass := trial_moment (m := m) 0
  rw [h0,mul_one] at mass
  apply corrected_time_moments m h3 (trial m) T _ hT (fun z => sq_nonneg _) 
  change 2 * ∑ x, |T * pathTarget m x - expectation m (trial m * mode (code x))| < _
  simpa only [trial_moment,mass]

def relationPoly (v : Fin m → ℤ) : Polynomial ℚ :=
  ∑ i, Polynomial.C (v i : ℚ) * (Polynomial.X ^ (i.val+1) +
    Polynomial.X ^ (2*m+1-(i.val+1)))

theorem frequency_zero_iff_dvd (v : Fin m → ℤ) :
    Phase.freq (energy m) v = 0 ↔ Polynomial.cyclotomic (2*m+1) ℚ ∣ relationPoly v := by
  let w := Complex.exp (2*Real.pi*Complex.I / (2*m+1 : ℕ))
  have hw : IsPrimitiveRoot w (2*m+1) := Complex.isPrimitiveRoot_exp _ (by omega)
  rw [← CyclotomicKernel.aeval_zero_iff _ (by omega) hw]
  have he : (Phase.freq (energy m) v : ℂ) = Polynomial.aeval w (relationPoly v) := by
    simp [Phase.freq,relationPoly,paired_energy,w]
  rw [← he]
  exact Complex.ofReal_eq_zero.symm

def rationalCoeff (m : ℕ) : ℕ → (Fin m → ℤ) → ℚ
  | 0, v => if relationPoly v % Polynomial.cyclotomic (2*m+1) ℚ = 0 then 1 else 0
  | k+1, v => (m:ℚ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, (1/2:ℚ) *
      (rationalCoeff m k ((unit i - unit j)+v) + rationalCoeff m k ((unit i - unit j)-v))

theorem coeff_eq_rational (k : ℕ) (v : Fin m → ℤ) :
    coeff m k v = (rationalCoeff m k v : ℝ) := by
  induction k generalizing v with
  | zero =>
    have test : (Phase.freq (energy m) v = 0) ↔
        relationPoly v % Polynomial.cyclotomic (2*m+1) ℚ = 0 :=
      (frequency_zero_iff_dvd v).trans EuclideanDomain.mod_eq_zero.symm
    by_cases h : Phase.freq (energy m) v = 0
    · simp only [coeff,rationalCoeff,if_pos h,if_pos (test.mp h),Rat.cast_one]
    · simp only [coeff,rationalCoeff,if_neg h,if_neg (mt test.mpr h),Rat.cast_zero]
  | succ k ih => simp [coeff,rationalCoeff,ih]

end PathUAM.OddMoments
#print axioms PathUAM.OddMoments.X_eq_normSq
#print axioms PathUAM.OddMoments.exact_power_moment




#print axioms PathUAM.OddMoments.trial_moment
#print axioms PathUAM.OddMoments.path_moments_of_trial_budget
#print axioms PathUAM.OddMoments.frequency_zero_iff_dvd
#print axioms PathUAM.OddMoments.coeff_eq_rational


