import PathUAM.PathEvenCanonicalSector

/-! DP III §2. Finite Fourier factorization on the actual positive-mode
phase closure. This uses the existing certified parity relation split.
No topological product identification, measure product assumption,
or independent phase-flow assumption is needed. Candidate source. -/
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace PathUAM.EvenSectorFourier
open EvenParity EvenGlobalCover

abbrev sectorEnergy (m : ℕ) (s : Bool) : Fin (sectorSize m s) → ℝ :=
  fun i => energy m (sectorEmbedding m s i)

theorem extend_character {m n : ℕ} (e : Fin n ↪ Fin m)
    (c : Fin n → ℤ) (z : Fin m → Circle) :
    Phase.char (extend e c) z = Phase.char c (fun i => z (e i)) := by
  classical
  unfold Phase.char
  calc
    _ = ∏ j ∈ sector e, z j ^ extend e c j := by
      symm
      apply Finset.prod_subset (Finset.subset_univ _)
      intro j _ hj
      have hz : extend e c j=0 := by
        by_contra hn
        exact hj (extend_supported e c j hn)
      rw [hz,zpow_zero]
    _ = _ := by
      rw [sector,Finset.prod_map]
      apply Finset.prod_congr rfl
      intro i _
      rw [extend_apply]

theorem mask_extend (m : ℕ) (s t : Bool) (c : Fin (sectorSize m s) → ℤ) :
    mask m t (extend (sectorEmbedding m s) c) =
      if t=s then extend (sectorEmbedding m s) c else 0 := by
  classical
  funext j
  by_cases hj : ∃ i, sectorEmbedding m s i=j
  · obtain ⟨i,rfl⟩ := hj
    have hi := sectorEmbedding_parity m s i
    cases s <;> cases t <;> simp_all [mask]
  · have hz := extend_outside (sectorEmbedding m s) c j hj
    by_cases h : t=s <;> simp [mask,h,hz]

theorem mask_distrib (m : ℕ) (s : Bool) (u v : Fin m → ℤ) :
    mask m s (u+v)=mask m s u+mask m s v := by
  funext j
  by_cases h : (j.val+1)%2=(if s then 1 else 0) <;> simp [mask,h]

theorem sector_freq_split (m : ℕ) (u : Fin (sectorSize m false) → ℤ)
    (v : Fin (sectorSize m true) → ℤ) :
    Phase.freq (energy m)
      (extend (sectorEmbedding m false) u+extend (sectorEmbedding m true) v)=0 ↔
      Phase.freq (sectorEnergy m false) u=0 ∧
      Phase.freq (sectorEnergy m true) v=0 := by
  rw [EvenParity.relation_split]
  simp [mask_distrib,mask_extend,extend_freq]

theorem character_add {n : ℕ} (u v : Fin n → ℤ) (z : Fin n → Circle) :
    (Phase.char (u+v) z:ℂ)=(Phase.char u z:ℂ)*(Phase.char v z:ℂ) := by
  simp [Phase.char,Pi.add_apply,zpow_add,Finset.prod_mul_distrib,Circle.coe_mul]

theorem haar_sector_character (m : ℕ) (s : Bool) (c : Fin (sectorSize m s) → ℤ) :
    (∫ z : Phase.group (energy m),
      (Phase.char (extend (sectorEmbedding m s) c) z.val:ℂ) ∂Phase.law (energy m)) =
    (∫ z : Phase.group (sectorEnergy m s),
      (Phase.char c z.val:ℂ) ∂Phase.law (sectorEnergy m s)) := by
  rw [Phase.haar_character,Phase.haar_character,extend_freq]

theorem haar_cross_sector_character (m : ℕ)
    (u : Fin (sectorSize m false) → ℤ) (v : Fin (sectorSize m true) → ℤ) :
    (∫ z : Phase.group (energy m),
      (Phase.char (extend (sectorEmbedding m false) u) z.val:ℂ) *
      (Phase.char (extend (sectorEmbedding m true) v) z.val:ℂ) ∂Phase.law (energy m)) =
    (∫ z : Phase.group (sectorEnergy m false),
      (Phase.char u z.val:ℂ) ∂Phase.law (sectorEnergy m false)) *
    (∫ z : Phase.group (sectorEnergy m true),
      (Phase.char v z.val:ℂ) ∂Phase.law (sectorEnergy m true)) := by
  simp_rw [← character_add]
  rw [Phase.haar_character,Phase.haar_character,Phase.haar_character,sector_freq_split]
  by_cases hu : Phase.freq (sectorEnergy m false) u=0 <;>
    by_cases hv : Phase.freq (sectorEnergy m true) v=0 <;> simp [hu,hv]

theorem continuous_character_eval {n : ℕ} (a : Fin n → ℝ) (u : Fin n → ℤ) :
    Continuous (fun z : Phase.group a => (Phase.char u z.val:ℂ)) := by
  have hc : Continuous (Phase.char u) := by unfold Phase.char; fun_prop
  exact continuous_subtype_val.comp (hc.comp continuous_subtype_val)

/-- Finite complex Fourier polynomials, with arbitrary coefficients and
arbitrary frequency lists. Frequencies need not be distinct. -/
def characterPolynomial {n : ℕ} {ι : Type*} (a : Fin n → ℝ) (S : Finset ι)
    (u : ι → Fin n → ℤ) (A : ι → ℂ) (z : Phase.group a) : ℂ :=
  ∑ i ∈ S, A i*(Phase.char (u i) z.val:ℂ)

theorem integral_characterPolynomial {n : ℕ} {ι : Type*} (a : Fin n → ℝ)
    (S : Finset ι) (u : ι → Fin n → ℤ) (A : ι → ℂ) :
    (∫ z, characterPolynomial a S u A z ∂Phase.law a) =
      ∑ i ∈ S, A i*(∫ z : Phase.group a,
        (Phase.char (u i) z.val:ℂ) ∂Phase.law a) := by
  unfold characterPolynomial
  rw [integral_finsetSum S (fun i _ =>
    (continuous_const.mul (continuous_character_eval a (u i))).integrable_of_hasCompactSupport
      (μ := Phase.law a) (HasCompactSupport.of_compactSpace _))]
  simp_rw [integral_const_mul]

/-- Exact factorization for arbitrary finite Fourier polynomials on the
two actual parity sectors; applicable to a corrected density times a mark
as soon as its finite-character representation is supplied. -/
theorem integral_sector_polynomial_product (m : ℕ) {ι κ : Type*}
    (S : Finset ι) (T : Finset κ)
    (u : ι → Fin (sectorSize m false) → ℤ)
    (v : κ → Fin (sectorSize m true) → ℤ)
    (A : ι → ℂ) (B : κ → ℂ) :
    (∫ z, characterPolynomial (energy m) S
        (fun i => extend (sectorEmbedding m false) (u i)) A z *
      characterPolynomial (energy m) T
        (fun j => extend (sectorEmbedding m true) (v j)) B z ∂Phase.law (energy m)) =
    (∫ z, characterPolynomial (sectorEnergy m false) S u A z ∂Phase.law (sectorEnergy m false)) *
    (∫ z, characterPolynomial (sectorEnergy m true) T v B z ∂Phase.law (sectorEnergy m true)) := by
  let U := fun i => extend (sectorEmbedding m false) (u i)
  let V := fun j => extend (sectorEmbedding m true) (v j)
  let F := fun (i : ι) (j : κ) (z : Phase.group (energy m)) =>
    (A i*B j)*((Phase.char (U i) z.val:ℂ)*(Phase.char (V j) z.val:ℂ))
  have hf (i : ι) (j : κ) : Integrable (F i j) (Phase.law (energy m)) :=
    (continuous_const.mul ((continuous_character_eval (energy m) (U i)).mul
      (continuous_character_eval (energy m) (V j)))).integrable_of_hasCompactSupport
        (μ := Phase.law (energy m)) (HasCompactSupport.of_compactSpace _)
  have hexpand (z : Phase.group (energy m)) :
      characterPolynomial (energy m) S U A z * characterPolynomial (energy m) T V B z =
        ∑ i ∈ S, ∑ j ∈ T, F i j z := by
    unfold characterPolynomial
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [F]
    ring
  change (∫ z, characterPolynomial (energy m) S U A z *
    characterPolynomial (energy m) T V B z ∂Phase.law (energy m)) = _
  simp_rw [hexpand]
  rw [integral_finsetSum S (fun i _ => integrable_finsetSum T (fun j _ => hf i j))]
  have hinner (i : ι) :
      (∫ z, ∑ j ∈ T, F i j z ∂Phase.law (energy m)) =
        ∑ j ∈ T, ∫ z, F i j z ∂Phase.law (energy m) :=
    integral_finsetSum T (fun j _ => hf i j)
  simp_rw [hinner]
  dsimp [F,U,V]
  simp_rw [integral_const_mul,haar_cross_sector_character]
  rw [integral_characterPolynomial,integral_characterPolynomial,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

end PathUAM.EvenSectorFourier
#print axioms PathUAM.EvenSectorFourier.extend_character
#print axioms PathUAM.EvenSectorFourier.mask_extend
#print axioms PathUAM.EvenSectorFourier.mask_distrib
#print axioms PathUAM.EvenSectorFourier.sector_freq_split
#print axioms PathUAM.EvenSectorFourier.character_add
#print axioms PathUAM.EvenSectorFourier.haar_sector_character
#print axioms PathUAM.EvenSectorFourier.haar_cross_sector_character
#print axioms PathUAM.EvenSectorFourier.continuous_character_eval
#print axioms PathUAM.EvenSectorFourier.integral_characterPolynomial
#print axioms PathUAM.EvenSectorFourier.integral_sector_polynomial_product
