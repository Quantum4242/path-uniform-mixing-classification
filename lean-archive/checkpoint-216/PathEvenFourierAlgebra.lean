import PathUAM.PathEvenSectorFourier
import PathUAM.PathEvenPhysicalSectorDensity
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! DP III §2. Closure of finite character expansions under the operations
used by the corrected polynomial density, and transfer to the full
physical phase group. The trial polynomial representation is a separate
input to the last lemma. Candidate source; no certification claimed. -/
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace PathUAM.EvenSectorFourier

variable {n : ℕ}
def HasFourier (a : Fin n → ℝ) (f : Phase.group a → ℂ) : Prop :=
  ∃ (ι : Type) (S : Finset ι) (u : ι → Fin n → ℤ) (A : ι → ℂ),
    ∀ z, f z=characterPolynomial a S u A z

theorem hasFourier_char (a : Fin n → ℝ) (u : Fin n → ℤ) :
    HasFourier a (fun z => (Phase.char u z.val:ℂ)) := by
  refine ⟨Unit, {()}, fun _ => u, fun _ => 1, ?_⟩
  intro z
  simp [characterPolynomial]

theorem hasFourier_const (a : Fin n → ℝ) (c : ℂ) :
    HasFourier a (fun _ => c) := by
  refine ⟨Unit, {()}, fun _ => 0, fun _ => c, ?_⟩
  intro z
  simp [characterPolynomial,Phase.char,Pi.zero_apply]

theorem hasFourier_add {a : Fin n → ℝ} {f g : Phase.group a → ℂ}
    (hf : HasFourier a f) (hg : HasFourier a g) :
    HasFourier a (fun z => f z+g z) := by
  obtain ⟨ι,S,u,A,h⟩ := hf
  obtain ⟨κ,T,v,B,k⟩ := hg
  refine ⟨ι ⊕ κ,S.disjSum T,Sum.elim u v,Sum.elim A B,?_⟩
  intro z
  rw [h z,k z]
  simp [characterPolynomial,Finset.sum_disjSum]

theorem hasFourier_scale {a : Fin n → ℝ} {f : Phase.group a → ℂ}
    (hf : HasFourier a f) (c : ℂ) :
    HasFourier a (fun z => c*f z) := by
  obtain ⟨ι,S,u,A,h⟩ := hf
  refine ⟨ι,S,u,fun i => c*A i,?_⟩
  intro z
  rw [h z]
  simp only [characterPolynomial,Finset.mul_sum,mul_assoc]

theorem hasFourier_mul {a : Fin n → ℝ} {f g : Phase.group a → ℂ}
    (hf : HasFourier a f) (hg : HasFourier a g) :
    HasFourier a (fun z => f z*g z) := by
  obtain ⟨ι,S,u,A,h⟩ := hf
  obtain ⟨κ,T,v,B,k⟩ := hg
  refine ⟨ι × κ,S ×ˢ T,fun p => u p.1+v p.2,fun p => A p.1*B p.2,?_⟩
  intro z
  rw [h z,k z]
  simp only [characterPolynomial,Finset.sum_product,character_add]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem hasFourier_sum {a : Fin n → ℝ} {ι : Type*} (S : Finset ι)
    (f : ι → Phase.group a → ℂ) (h : ∀ i∈S,HasFourier a (f i)) :
    HasFourier a (fun z => ∑ i∈S,f i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hasFourier_const a 0
  | @insert i S hi ih =>
    have hf := h i (Finset.mem_insert_self _ _)
    have hg := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi] using hasFourier_add hf hg

theorem char_neg (u : Fin n → ℤ) (z : Fin n → Circle) :
    Phase.char (-u) z = (Phase.char u z)⁻¹ := by
  simp [Phase.char,Pi.neg_apply,zpow_neg,Finset.prod_inv_distrib]

theorem hasFourier_cosine (a : Fin n → ℝ) (u : Fin n → ℤ) :
    HasFourier a (fun z => (Phase.cosine a u z:ℂ)) := by
  have h := hasFourier_scale
    (hasFourier_add (hasFourier_char a u) (hasFourier_char a (-u))) (1/2)
  have he : (fun z => (Phase.cosine a u z:ℂ)) =
      fun z => (1/2:ℂ)*((Phase.char u z.val:ℂ)+(Phase.char (-u) z.val:ℂ)) := by
    funext z
    rw [char_neg,Circle.coe_inv_eq_conj]
    apply Complex.ext <;> simp [Phase.cosine,Complex.mul_re,Complex.mul_im,
      Complex.add_re,Complex.add_im,Complex.div_re,Complex.div_im] <;> ring
  rwa [he]

open EvenGlobalCover EvenParity

/-- Actual phase restriction sends the closure of the full time orbit
into the closure of the restricted time orbit. -/
def restrictSector (m : ℕ) (s : Bool) (z : Phase.group (energy m)) :
    Phase.group (sectorEnergy m s) := by
  let R : (Fin m → Circle) → (Fin (sectorSize m s) → Circle) :=
    fun w i => w (sectorEmbedding m s i)
  have hc : Continuous R := continuous_pi (fun i => continuous_apply (sectorEmbedding m s i))
  have hclosed : IsClosed (R ⁻¹' (Phase.group (sectorEnergy m s) : Set _)) :=
    (Phase.group (sectorEnergy m s)).isClosed'.preimage hc
  have hi : (Phase.orbit (energy m) : Set _) ⊆ R ⁻¹' (Phase.group (sectorEnergy m s) : Set _) := by
    rintro w ⟨t,rfl⟩
    exact (Phase.orbit (sectorEnergy m s)).le_topologicalClosure
      (show R (fun i => Circle.exp (t*energy m i)) ∈ Phase.orbit (sectorEnergy m s) from ⟨t,rfl⟩)
  refine ⟨R z.val,?_⟩
  exact closure_minimal hi hclosed z.property

theorem restrictSector_val (m : ℕ) (s : Bool) (z : Phase.group (energy m))
    (i : Fin (sectorSize m s)) :
    (restrictSector m s z).val i=z.val (sectorEmbedding m s i) := rfl

theorem continuous_restrictSector (m : ℕ) (s : Bool) :
    Continuous (restrictSector m s) := by
  apply Continuous.subtype_mk
  exact continuous_pi (fun i => (continuous_apply (sectorEmbedding m s i)).comp continuous_subtype_val)

theorem integral_factor_fourier (m : ℕ)
    (f : Phase.group (sectorEnergy m false) → ℂ)
    (g : Phase.group (sectorEnergy m true) → ℂ)
    (hf : HasFourier (sectorEnergy m false) f)
    (hg : HasFourier (sectorEnergy m true) g) :
    (∫ z, f (restrictSector m false z)*g (restrictSector m true z) ∂Phase.law (energy m)) =
      (∫ z, f z ∂Phase.law (sectorEnergy m false)) *
      (∫ z, g z ∂Phase.law (sectorEnergy m true)) := by
  obtain ⟨ι,S,u,A,h⟩ := hf
  obtain ⟨κ,T,v,B,k⟩ := hg
  simp_rw [h,k]
  have hp (s : Bool) {τ : Type} (U : Finset τ)
      (w : τ → Fin (sectorSize m s) → ℤ) (D : τ → ℂ)
      (z : Phase.group (energy m)) :
      characterPolynomial (sectorEnergy m s) U w D (restrictSector m s z)=
        characterPolynomial (energy m) U (fun j => extend (sectorEmbedding m s) (w j)) D z := by
    unfold characterPolynomial
    apply Finset.sum_congr rfl
    intro i _
    rw [extend_character]
    rfl
  simp_rw [hp]
  exact integral_sector_polynomial_product m S T u v A B

/-- Real-valued finite Fourier functions inherit the exact product integral
on the actual phase closure. -/
theorem integral_factor_real (m : ℕ)
    (f : Phase.group (sectorEnergy m false) → ℝ)
    (g : Phase.group (sectorEnergy m true) → ℝ)
    (hf : HasFourier (sectorEnergy m false) (fun z => (f z:ℂ)))
    (hg : HasFourier (sectorEnergy m true) (fun z => (g z:ℂ))) :
    (∫ z, f (restrictSector m false z)*g (restrictSector m true z) ∂Phase.law (energy m)) =
      (∫ z, f z ∂Phase.law (sectorEnergy m false)) *
      (∫ z, g z ∂Phase.law (sectorEnergy m true)) := by
  have h := integral_factor_fourier m (fun z => (f z:ℂ)) (fun z => (g z:ℂ)) hf hg
  simp only [← Complex.ofReal_mul,integral_complex_ofReal] at h
  exact Complex.ofReal_injective h

/-- Closure under the precise affine correction used in PathCorrection,
without imposing any extra frequency or measure assumption. -/
theorem hasFourier_corrected_formula (a : Fin n → ℝ)
    {ι : Type*} [Fintype ι] (F : Phase.group a → ℝ)
    (v : ι → Fin n → ℤ) (K L : ℝ) (D : ι → ℝ)
    (hF : HasFourier a (fun z => (F z:ℂ))) :
    HasFourier a (fun z => ((K*(F z+L+∑ i,D i*Phase.cosine a (v i) z)):ℝ):ℂ) := by
  have h := hasFourier_add (hasFourier_add hF (hasFourier_const a (L:ℂ)))
    (hasFourier_sum Finset.univ
      (fun i z => (D i:ℂ)*(Phase.cosine a (v i) z:ℂ))
      (fun i _ => hasFourier_scale (hasFourier_cosine a (v i)) (D i:ℂ)))
  have h' := hasFourier_scale h (K:ℂ)
  simpa only [Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_sum] using h'

/-- The exact unsimplified trial polynomial from DP III §3. It is
defined even at n=0 (Lean division by zero is total); all physical uses
have n≥2. Its equality with EvenFourier.trial is a separate source bridge. -/
def paperTrial (a : Fin n → ℝ) (b : Bool) (z : Phase.group a) : ℝ :=
  let S := ∑ i : Fin n, Phase.cosine a (OddMoments.unit i) z
  let T := ∑ i : Fin n, Phase.cosine a (OddMoments.unit i+OddMoments.unit i) z
  let X := (2/(n:ℝ))*(S+(if b then (1:ℝ)/2 else 0))^2
  (10000-3707*X+254*X^2-1336*T/(n:ℝ))^2

theorem hasFourier_paperTrial (a : Fin n → ℝ) (b : Bool) :
    HasFourier a (fun z => (paperTrial a b z:ℂ)) := by
  let S := fun z : Phase.group a => ∑ i : Fin n, (Phase.cosine a (OddMoments.unit i) z:ℂ)
  let T := fun z : Phase.group a => ∑ i : Fin n,
    (Phase.cosine a (OddMoments.unit i+OddMoments.unit i) z:ℂ)
  let d : ℂ := (if b then (1:ℝ)/2 else 0 : ℝ)
  let P := fun z : Phase.group a => S z+d
  let X := fun z : Phase.group a => (2/(n:ℂ))*(P z*P z)
  let Q := fun z : Phase.group a =>
    10000+(-3707:ℂ)*X z+254*(X z*X z)+(-1336/(n:ℂ))*T z
  have hS : HasFourier a S :=
    hasFourier_sum Finset.univ _ (fun i _ => hasFourier_cosine a (OddMoments.unit i))
  have hT : HasFourier a T :=
    hasFourier_sum Finset.univ _ (fun i _ =>
      hasFourier_cosine a (OddMoments.unit i+OddMoments.unit i))
  have hP : HasFourier a P := hasFourier_add hS (hasFourier_const a d)
  have hX : HasFourier a X := hasFourier_scale (hasFourier_mul hP hP) (2/(n:ℂ))
  have hQ : HasFourier a Q :=
    hasFourier_add
      (hasFourier_add
        (hasFourier_add (hasFourier_const a 10000) (hasFourier_scale hX (-3707)))
        (hasFourier_scale (hasFourier_mul hX hX) 254))
      (hasFourier_scale hT (-1336/(n:ℂ)))
  have h := hasFourier_mul hQ hQ
  have he : (fun z => (paperTrial a b z:ℂ))=fun z => Q z*Q z := by
    funext z
    dsimp [paperTrial,Q,X,P,S,T,d]
    push_cast
    ring
  rwa [he]

end PathUAM.EvenSectorFourier
#print axioms PathUAM.EvenSectorFourier.hasFourier_char
#print axioms PathUAM.EvenSectorFourier.hasFourier_const
#print axioms PathUAM.EvenSectorFourier.hasFourier_add
#print axioms PathUAM.EvenSectorFourier.hasFourier_scale
#print axioms PathUAM.EvenSectorFourier.hasFourier_mul
#print axioms PathUAM.EvenSectorFourier.hasFourier_sum
#print axioms PathUAM.EvenSectorFourier.char_neg
#print axioms PathUAM.EvenSectorFourier.hasFourier_cosine
#print axioms PathUAM.EvenSectorFourier.restrictSector_val
#print axioms PathUAM.EvenSectorFourier.continuous_restrictSector
#print axioms PathUAM.EvenSectorFourier.integral_factor_fourier
#print axioms PathUAM.EvenSectorFourier.integral_factor_real
#print axioms PathUAM.EvenSectorFourier.hasFourier_corrected_formula
#print axioms PathUAM.EvenSectorFourier.hasFourier_paperTrial
