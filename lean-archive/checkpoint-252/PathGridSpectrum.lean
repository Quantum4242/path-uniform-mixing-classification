import PathUAM.PathZSpectrum
import PathUAM.PathZZZOddMoments
import PathUAM.PathGridArithmetic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! Algebraicity of the cosine energies used in the actual path spectrum.
The root-pair identity is the same as OddMoments.paired_energy. -/
noncomputable section
namespace PathUAM.GridSpectrum

theorem cosine_energy_algebraic (q k : ℕ) (hq : 0<q) (hk : k≤q) :
    IsAlgebraic ℤ (2 * Real.cos ((2*Real.pi/(q:ℝ))*(k:ℝ))) := by
  let w := Complex.exp (2*Real.pi*Complex.I/q)
  have hw : IsPrimitiveRoot w q := Complex.isPrimitiveRoot_exp q (by omega)
  have hwint : IsIntegral ℤ w := hw.isIntegral hq
  have hinv : w^(q-k) = (w^k)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add, Nat.sub_add_cancel hk, hw.pow_eq_one]
  have hpow : w^k = Complex.exp ((((2*Real.pi/(q:ℝ))*(k:ℝ) : ℝ):ℂ)*Complex.I) := by
    change Complex.exp _ ^ _ = _
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have he : ((2 * Real.cos ((2*Real.pi/(q:ℝ))*(k:ℝ)) : ℝ):ℂ) =
      w^k+w^(q-k) := by
    rw [hinv, hpow, ← Complex.exp_neg]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
    push_cast
    ring
  apply (isAlgebraic_algebraMap_iff (R := ℤ) (S := ℝ) (A := ℂ)
    Complex.ofReal_injective).mp
  change IsAlgebraic ℤ (((2 * Real.cos ((2*Real.pi/(q:ℝ))*(k:ℝ))) : ℝ) : ℂ)
  rw [he]
  exact ((hwint.pow k).add (hwint.pow (q-k))).isAlgebraic

theorem odd_energy_algebraic (m : ℕ) (i : Fin m) :
    IsAlgebraic ℤ (OddMoments.energy m i) := by
  unfold OddMoments.energy
  push_cast
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using
    cosine_energy_algebraic (2*m+1) (i.val+1) (by omega) (by have := i.isLt; omega)

theorem spectrum_value_algebraic {N : ℕ} (r : Fin N) :
    IsAlgebraic ℤ (Spectrum.value r) := by
  have he : (2*Real.pi/((2*(N+1):ℕ):ℝ))*((r.val+1:ℕ):ℝ) = Spectrum.angle r := by
    unfold Spectrum.angle
    push_cast
    field_simp
    <;> ring
  have h := cosine_energy_algebraic (2*(N+1)) (r.val+1) (by omega) (by have := r.isLt; omega)
  rw [he] at h
  exact h

end PathUAM.GridSpectrum
#print axioms PathUAM.GridSpectrum.cosine_energy_algebraic
#print axioms PathUAM.GridSpectrum.odd_energy_algebraic
#print axioms PathUAM.GridSpectrum.spectrum_value_algebraic
