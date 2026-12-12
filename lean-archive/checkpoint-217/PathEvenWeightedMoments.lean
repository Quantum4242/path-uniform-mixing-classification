import PathUAM.PathEvenFourierAlgebra
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! DP III §2. The two corrected sector laws give a positive density on
the actual physical phase closure. Factor the weighted characters, not
just the unweighted Haar characters. Candidate source. -/
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace PathUAM.EvenSectorFourier
open EvenGlobalCover EvenParity

variable {n : ℕ}
def weightedChar (a : Fin n → ℝ) (f : Phase.group a → ℝ)
    (u : Fin n → ℤ) : ℂ :=
  ∫ z, (f z:ℂ)*(Phase.char u z.val:ℂ) ∂Phase.law a

theorem weightedChar_zero (a : Fin n → ℝ) (f : Phase.group a → ℝ) :
    weightedChar a f 0 = ((∫ z, f z ∂Phase.law a):ℂ) := by
  unfold weightedChar
  simp [Phase.char,Pi.zero_apply,integral_complex_ofReal]

theorem character_inv (a : Fin n → ℝ) (u : Fin n → ℤ)
    (z : Phase.group a) :
    Phase.char u (z⁻¹).val = (Phase.char u z.val)⁻¹ := by
  change Phase.char u (z.val⁻¹) = _
  simp [Phase.char,Pi.inv_apply,inv_zpow,Finset.prod_inv_distrib]

theorem cosine_inv (a : Fin n → ℝ) (u : Fin n → ℤ) (z : Phase.group a) :
    Phase.cosine a u z⁻¹=Phase.cosine a u z := by
  simp [Phase.cosine,character_inv,Circle.coe_inv_eq_conj]

theorem weightedChar_re (a : Fin n → ℝ) (f : Phase.group a → ℝ)
    (hf : Continuous f) (u : Fin n → ℤ) :
    (weightedChar a f u).re =
      ∫ z, f z*Phase.cosine a u z ∂Phase.law a := by
  have hcont : Continuous (fun z : Phase.group a => (f z:ℂ)*(Phase.char u z.val:ℂ)) :=
    (Complex.continuous_ofReal.comp hf).mul (continuous_character_eval a u)
  have hi := hcont.integrable_of_hasCompactSupport (μ := Phase.law a)
    (HasCompactSupport.of_compactSpace _)
  unfold weightedChar
  rw [← integral_re hi]
  simp [Phase.cosine,Complex.mul_re]

theorem weightedChar_im_zero (a : Fin n → ℝ) (f : Phase.group a → ℝ)
    (hf : ∀ z, f z⁻¹=f z) (u : Fin n → ℤ) :
    (weightedChar a f u).im=0 := by
  let F := fun z : Phase.group a => (f z:ℂ)*(Phase.char u z.val:ℂ)
  letI : (Phase.law a).IsInvInvariant := by
    unfold Phase.law
    infer_instance
  have h := integral_inv_eq_self F (Phase.law a)
  have he : (fun z : Phase.group a => F z⁻¹) = fun z => star (F z) := by
    funext z
    simp [F,hf,character_inv,Circle.coe_inv_eq_conj]
  change (∫ z, F z⁻¹ ∂Phase.law a) = _ at h
  rw [he] at h
  have hc : (∫ z, star (F z) ∂Phase.law a) = star (∫ z, F z ∂Phase.law a) := by
    exact integral_conj
  rw [hc] at h
  have hm := congrArg Complex.im h
  change (star (weightedChar a f u)).im=(weightedChar a f u).im at hm
  simp at hm
  linarith

theorem weightedChar_of_cosine (a : Fin n → ℝ) (f : Phase.group a → ℝ)
    (hc : Continuous f) (hs : ∀ z, f z⁻¹=f z) (u : Fin n → ℤ) :
    weightedChar a f u =
      ((∫ z, f z*Phase.cosine a u z ∂Phase.law a):ℂ) := by
  apply Complex.ext
  · simpa using weightedChar_re a f hc u
  · simpa using weightedChar_im_zero a f hs u

def productDensity (m : ℕ)
    (f : Phase.group (sectorEnergy m false) → ℝ)
    (g : Phase.group (sectorEnergy m true) → ℝ)
    (z : Phase.group (energy m)) : ℝ :=
  f (restrictSector m false z)*g (restrictSector m true z)

theorem productDensity_pos (m : ℕ) (f : Phase.group (sectorEnergy m false) → ℝ)
    (g : Phase.group (sectorEnergy m true) → ℝ)
    (hf : ∀ z,0<f z) (hg : ∀ z,0<g z) (z : Phase.group (energy m)) :
    0<productDensity m f g z :=
  mul_pos (hf _) (hg _)

theorem productDensity_continuous (m : ℕ)
    (f : Phase.group (sectorEnergy m false) → ℝ)
    (g : Phase.group (sectorEnergy m true) → ℝ)
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (productDensity m f g) :=
  (hf.comp (continuous_restrictSector m false)).mul
    (hg.comp (continuous_restrictSector m true))

theorem productDensity_mass (m : ℕ)
    (f : Phase.group (sectorEnergy m false) → ℝ)
    (g : Phase.group (sectorEnergy m true) → ℝ)
    (hf : HasFourier (sectorEnergy m false) (fun z => (f z:ℂ)))
    (hg : HasFourier (sectorEnergy m true) (fun z => (g z:ℂ)))
    (hmf : (∫ z, f z ∂Phase.law (sectorEnergy m false))=1)
    (hmg : (∫ z, g z ∂Phase.law (sectorEnergy m true))=1) :
    (∫ z, productDensity m f g z ∂Phase.law (energy m))=1 := by
  unfold productDensity
  rw [integral_factor_real m f g hf hg,hmf,hmg,mul_one]

/-- Weighted characters factor on the actual phase closure, for all
integer marks, including opposite signs and zero frequency. -/
theorem productDensity_character (m : ℕ)
    (f : Phase.group (sectorEnergy m false) → ℝ)
    (g : Phase.group (sectorEnergy m true) → ℝ)
    (hf : HasFourier (sectorEnergy m false) (fun z => (f z:ℂ)))
    (hg : HasFourier (sectorEnergy m true) (fun z => (g z:ℂ)))
    (u : Fin (sectorSize m false) → ℤ) (v : Fin (sectorSize m true) → ℤ) :
    weightedChar (energy m) (productDensity m f g)
      (extend (sectorEmbedding m false) u+extend (sectorEmbedding m true) v) =
      weightedChar (sectorEnergy m false) f u*weightedChar (sectorEnergy m true) g v := by
  let F := fun z : Phase.group (sectorEnergy m false) => (f z:ℂ)*(Phase.char u z.val:ℂ)
  let G := fun z : Phase.group (sectorEnergy m true) => (g z:ℂ)*(Phase.char v z.val:ℂ)
  have hF : HasFourier (sectorEnergy m false) F :=
    hasFourier_mul hf (hasFourier_char _ u)
  have hG : HasFourier (sectorEnergy m true) G :=
    hasFourier_mul hg (hasFourier_char _ v)
  have h := integral_factor_fourier m F G hF hG
  unfold weightedChar
  rw [← h]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  rw [character_add,extend_character,extend_character]
  change ((f (restrictSector m false z)*g (restrictSector m true z):ℝ):ℂ)*
      ((Phase.char u (restrictSector m false z).val:ℂ)*
       (Phase.char v (restrictSector m true z).val:ℂ)) = F (restrictSector m false z)*G (restrictSector m true z)
  simp only [Complex.ofReal_mul,F,G]
  ring

/-- Exact real cosine moments are obtained from the two sector moments.
Conjugation symmetry is the condition that eliminates sine contributions. -/
theorem productDensity_cosine (m : ℕ)
    (f : Phase.group (sectorEnergy m false) → ℝ)
    (g : Phase.group (sectorEnergy m true) → ℝ)
    (hf : HasFourier (sectorEnergy m false) (fun z => (f z:ℂ)))
    (hg : HasFourier (sectorEnergy m true) (fun z => (g z:ℂ)))
    (hcf : Continuous f) (hcg : Continuous g)
    (hsf : ∀ z, f z⁻¹=f z) (hsg : ∀ z, g z⁻¹=g z)
    (u : Fin (sectorSize m false) → ℤ) (v : Fin (sectorSize m true) → ℤ) :
    (∫ z, productDensity m f g z*
      Phase.cosine (energy m)
        (extend (sectorEmbedding m false) u+extend (sectorEmbedding m true) v) z
        ∂Phase.law (energy m)) =
      (∫ z, f z*Phase.cosine (sectorEnergy m false) u z ∂Phase.law (sectorEnergy m false)) *
      (∫ z, g z*Phase.cosine (sectorEnergy m true) v z ∂Phase.law (sectorEnergy m true)) := by
  rw [← weightedChar_re _ _ (productDensity_continuous m f g hcf hcg),
    productDensity_character m f g hf hg,
    weightedChar_of_cosine _ f hcf hsf,weightedChar_of_cosine _ g hcg hsg]
  simp [Complex.mul_re]

/-- A zero singleton mean in either sector forces every cross-sector
pair of signed singleton marks to have zero mean. -/
theorem cross_cosine_zero (m : ℕ)
    (f : Phase.group (sectorEnergy m false) → ℝ)
    (g : Phase.group (sectorEnergy m true) → ℝ)
    (hf : HasFourier (sectorEnergy m false) (fun z => (f z:ℂ)))
    (hg : HasFourier (sectorEnergy m true) (fun z => (g z:ℂ)))
    (hcf : Continuous f) (hcg : Continuous g)
    (hsf : ∀ z, f z⁻¹=f z) (hsg : ∀ z, g z⁻¹=g z)
    (u : Fin (sectorSize m false) → ℤ) (v : Fin (sectorSize m true) → ℤ)
    (hz : (∫ z, f z*Phase.cosine (sectorEnergy m false) u z ∂Phase.law (sectorEnergy m false))=0 ∨
      (∫ z, g z*Phase.cosine (sectorEnergy m true) v z ∂Phase.law (sectorEnergy m true))=0) :
    (∫ z, productDensity m f g z*
      Phase.cosine (energy m)
        (extend (sectorEmbedding m false) u+extend (sectorEmbedding m true) v) z
        ∂Phase.law (energy m))=0 := by
  rw [productDensity_cosine m f g hf hg hcf hcg hsf hsg]
  rcases hz with hz|hz <;> simp [hz]

end PathUAM.EvenSectorFourier
#print axioms PathUAM.EvenSectorFourier.weightedChar_zero
#print axioms PathUAM.EvenSectorFourier.character_inv
#print axioms PathUAM.EvenSectorFourier.cosine_inv
#print axioms PathUAM.EvenSectorFourier.weightedChar_re
#print axioms PathUAM.EvenSectorFourier.weightedChar_im_zero
#print axioms PathUAM.EvenSectorFourier.weightedChar_of_cosine
#print axioms PathUAM.EvenSectorFourier.productDensity_pos
#print axioms PathUAM.EvenSectorFourier.productDensity_continuous
#print axioms PathUAM.EvenSectorFourier.productDensity_mass
#print axioms PathUAM.EvenSectorFourier.productDensity_character
#print axioms PathUAM.EvenSectorFourier.productDensity_cosine
#print axioms PathUAM.EvenSectorFourier.cross_cosine_zero
