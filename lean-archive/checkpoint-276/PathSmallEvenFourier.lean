import PathUAM.PathEvenSmallDensity
import PathUAM.PathGridEvenTransport

/-! Exact rational cosine polynomials on the actual phase closure.
All integrations reduce to the existing Haar Gram identity and a
finite weight test. No numerical quadrature or extra axioms. -/
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace PathUAM.Classification.SmallFourier

abbrev Term (m : ℕ) := (Fin m → ℤ) × ℚ
abbrev Poly (m : ℕ) := List (Term m)
variable {m : ℕ}

def eval (a : Fin m → ℝ) : Poly m → Phase.group a → ℝ
  | [], _ => 0
  | p::P,z => (p.2:ℝ)*Phase.cosine a p.1 z+eval a P z

theorem cosine_cont (a : Fin m → ℝ) (v : Fin m → ℤ) :
    Continuous (Phase.cosine a v) :=
  Complex.continuous_re.comp (GridCharacters.monomial a v).continuous

theorem eval_cont (a : Fin m → ℝ) (P : Poly m) : Continuous (eval a P) := by
  induction P with
  | nil => exact continuous_const
  | cons p P ih =>
    exact (continuous_const.mul (cosine_cont a p.1)).add ih

def density (a : Fin m → ℝ) (P : Poly m) : C(Phase.group a,ℝ) :=
  ⟨eval a P,eval_cont a P⟩

theorem cosine_zero (a : Fin m → ℝ) (z : Phase.group a) :
    Phase.cosine a 0 z=1 := by simp [Phase.cosine,Phase.char,Pi.zero_apply]

theorem cosine_product (a : Fin m → ℝ) (v w : Fin m → ℤ) (z : Phase.group a) :
    Phase.cosine a v z*Phase.cosine a w z =
      (Phase.cosine a (v+w) z+Phase.cosine a (v-w) z)/2 := by
  have plus : Phase.char (v+w) z.val = Phase.char v z.val*Phase.char w z.val := by
    simp [Phase.char,zpow_add,Finset.prod_mul_distrib]
  have minus : Phase.char (v-w) z.val = Phase.char v z.val*(Phase.char w z.val)⁻¹ := by
    simp [Phase.char,sub_eq_add_neg,zpow_add,Finset.prod_mul_distrib,Finset.prod_inv_distrib]
  simp only [Phase.cosine,plus,minus,Circle.coe_mul,Circle.coe_inv_eq_conj,
    Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem cosine_double (a : Fin m → ℝ) (v : Fin m → ℤ) (z : Phase.group a) :
    Phase.cosine a (v+v) z=2*(Phase.cosine a v z)^2-1 := by
  have h := cosine_product a v v z
  rw [sub_self,cosine_zero] at h
  nlinarith only [h]

def mulTerm (p : Term m) : Poly m → Poly m
  | [] => []
  | q::Q => (p.1+q.1,p.2*q.2/2)::(p.1-q.1,p.2*q.2/2)::mulTerm p Q

def mulPoly : Poly m → Poly m → Poly m
  | [],_ => []
  | p::P,Q => mulTerm p Q ++ mulPoly P Q

theorem eval_append (a : Fin m → ℝ) (P Q : Poly m) (z : Phase.group a) :
    eval a (P++Q) z=eval a P z+eval a Q z := by
  induction P with
  | nil => simp [eval]
  | cons p P ih => simp only [List.cons_append,eval,ih]; ring

theorem eval_mulTerm (a : Fin m → ℝ) (p : Term m) (Q : Poly m) (z : Phase.group a) :
    eval a (mulTerm p Q) z=(p.2:ℝ)*Phase.cosine a p.1 z*eval a Q z := by
  induction Q with
  | nil => simp [mulTerm,eval]
  | cons q Q ih =>
    simp only [mulTerm,eval,ih,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat]
    rw [mul_add]
    rw [show (p.2:ℝ)*Phase.cosine a p.1 z*((q.2:ℝ)*Phase.cosine a q.1 z) =
      ((p.2:ℝ)*(q.2:ℝ))*(Phase.cosine a p.1 z*Phase.cosine a q.1 z) by ring]
    rw [cosine_product a p.1 q.1 z]
    ring

theorem eval_mulPoly (a : Fin m → ℝ) (P Q : Poly m) (z : Phase.group a) :
    eval a (mulPoly P Q) z=eval a P z*eval a Q z := by
  induction P with
  | nil => simp [mulPoly,eval]
  | cons p P ih =>
    simp only [mulPoly,eval_append,eval_mulTerm,ih,eval]
    ring

def gram (v w : Fin m → ℤ) : ℚ :=
  ((if v+w=0 then 1 else 0)+(if v-w=0 then 1 else 0))/2

def coeff : Poly m → (Fin m → ℤ) → ℚ
  | [],_ => 0
  | p::P,w => p.2*gram p.1 w+coeff P w

def shortOK : Poly m → (Fin m → ℤ) → Bool
  | [],_ => true
  | p::P,w => decide (OddMoments.weight (p.1+w)≤10) &&
      decide (OddMoments.weight (p.1-w)≤10) && shortOK P w

theorem integral_coeff (a : Fin m → ℝ) (P : Poly m) (w : Fin m → ℤ)
    (hfree : ∀ v : Fin m → ℤ, OddMoments.weight v≤10 → Phase.freq a v=0 → v=0)
    (hOK : shortOK P w=true) :
    (∫ z,eval a P z*Phase.cosine a w z ∂Phase.law a)=(coeff P w:ℝ) := by
  induction P with
  | nil => simp [eval,coeff]
  | cons p P ih =>
    simp only [shortOK,Bool.and_eq_true,decide_eq_true_eq] at hOK
    have hw₁ : OddMoments.weight (p.1+w)≤10 := hOK.1.1
    have hw₂ : OddMoments.weight (p.1-w)≤10 := hOK.1.2
    have hP : shortOK P w=true := hOK.2
    have hz₁ : Phase.freq a (p.1+w)=0 ↔ p.1+w=0 :=
      ⟨hfree _ hw₁,fun h => by rw [h]; simp [Phase.freq]⟩
    have hz₂ : Phase.freq a (p.1-w)=0 ↔ p.1-w=0 :=
      ⟨hfree _ hw₂,fun h => by rw [h]; simp [Phase.freq]⟩
    have hint (f : Phase.group a → ℝ) (hf : Continuous f) : Integrable f (Phase.law a) :=
      hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hc : Continuous (fun _ : Phase.group a => (p.2:ℝ)) := continuous_const
    have h₁ : Integrable
        (fun z : Phase.group a => (p.2:ℝ)*Phase.cosine a p.1 z*Phase.cosine a w z)
        (Phase.law a) :=
      hint _ ((hc.mul (cosine_cont a p.1)).mul (cosine_cont a w))
    have h₂ : Integrable
        (fun z : Phase.group a => eval a P z*Phase.cosine a w z)
        (Phase.law a) :=
      hint _ ((eval_cont a P).mul (cosine_cont a w))
    simp only [eval,add_mul]
    rw [integral_add h₁ h₂]
    simp_rw [mul_assoc]
    rw [integral_const_mul,Phase.haar_gram,hz₁,hz₂,ih hP]
    simp only [coeff,gram,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat]
    split_ifs <;> norm_num

def singleton (m : ℕ) (N : ℚ) (b : Bool) (i : Fin m) : Poly m :=
  [(0,1),(OddMoments.unit i+OddMoments.unit i,-2/N),
    (OddMoments.unit i,if b then -2/N else 0)]

def pair (i j : Fin m) : Poly m :=
  let u := OddMoments.unit i
  let v := OddMoments.unit j
  [(0,1),(u+u,-2/7),(v+v,-2/7),(u+v,-2/7),(u-v,-2/7),
    (u+u+(v+v),1/8),(u+u-(v+v),1/8)]

theorem eval_singleton (a : Fin m → ℝ) (N : ℚ) (b : Bool) (i : Fin m)
    (z : Phase.group a) :
    eval a (singleton m N b i) z =
      singletonDensity (N:ℝ) b (Phase.cosine a (OddMoments.unit i) z) := by
  simp only [singleton,eval,cosine_zero,cosine_double,singletonDensity]
  cases b <;> push_cast <;> simp <;> ring

theorem eval_pair (a : Fin m → ℝ) (i j : Fin m) (z : Phase.group a) :
    eval a (pair i j) z =
      pairDensity (Phase.cosine a (OddMoments.unit i) z)
        (Phase.cosine a (OddMoments.unit j) z) := by
  let u := OddMoments.unit i
  let v := OddMoments.unit j
  have h := cosine_product a u v z
  have H := cosine_product a (u+u) (v+v) z
  change Phase.cosine a u z*Phase.cosine a v z =
    (Phase.cosine a (u+v) z+Phase.cosine a (u-v) z)/2 at h
  rw [cosine_double,cosine_double] at H
  simp only [pair,eval,cosine_zero,cosine_double,pairDensity]
  push_cast
  change _ = _
  dsimp [u,v] at h H
  nlinarith only [h,H]

theorem cosine_bounds (a : Fin m → ℝ) (v : Fin m → ℤ) (z : Phase.group a) :
    -1≤Phase.cosine a v z ∧ Phase.cosine a v z≤1 := by
  have h := (Complex.abs_re_le_norm (Phase.char v z.val:ℂ)).trans_eq
    (Circle.norm_coe _)
  exact abs_le.mp h

def p4 : Poly 1 := singleton 1 3 false 0
def p6 : Poly 2 := mulPoly (singleton 2 5 true 0) (singleton 2 5 false 1)
def p8 : Poly 3 := mulPoly (pair 0 2) (singleton 3 7 true 1)

theorem p4_pos (z : Phase.group (EvenParity.energy 1)) : 0<eval _ p4 z := by
  rw [p4,eval_singleton]
  obtain ⟨hl,hu⟩ := cosine_bounds (EvenParity.energy 1) (OddMoments.unit 0) z
  exact singleton_density_pos _ _ false (by norm_num) hl hu (by norm_num)

theorem p6_pos (z : Phase.group (EvenParity.energy 2)) : 0<eval _ p6 z := by
  rw [p6,eval_mulPoly,eval_singleton,eval_singleton]
  obtain ⟨hl,hu⟩ := cosine_bounds (EvenParity.energy 2) (OddMoments.unit 0) z
  obtain ⟨hl',hu'⟩ := cosine_bounds (EvenParity.energy 2) (OddMoments.unit 1) z
  exact mul_pos (singleton_density_pos _ _ true (by norm_num) hl hu (by norm_num))
    (singleton_density_pos _ _ false (by norm_num) hl' hu' (by norm_num))

theorem p8_pos (z : Phase.group (EvenParity.energy 3)) : 0<eval _ p8 z := by
  rw [p8,eval_mulPoly,eval_pair,eval_singleton]
  obtain ⟨hl,hu⟩ := cosine_bounds (EvenParity.energy 3) (OddMoments.unit 0) z
  obtain ⟨hl',hu'⟩ := cosine_bounds (EvenParity.energy 3) (OddMoments.unit 2) z
  obtain ⟨hl'',hu''⟩ := cosine_bounds (EvenParity.energy 3) (OddMoments.unit 1) z
  exact mul_pos (lt_of_lt_of_le (by norm_num) (pair_density_floor _ _ hl hu hl' hu'))
    (singleton_density_pos _ _ true (by norm_num) hl'' hu'' (by norm_num))

end PathUAM.Classification.SmallFourier
#print axioms PathUAM.Classification.SmallFourier.eval_cont
#print axioms PathUAM.Classification.SmallFourier.cosine_product
#print axioms PathUAM.Classification.SmallFourier.eval_mulPoly
#print axioms PathUAM.Classification.SmallFourier.integral_coeff
#print axioms PathUAM.Classification.SmallFourier.eval_singleton
#print axioms PathUAM.Classification.SmallFourier.eval_pair
#print axioms PathUAM.Classification.SmallFourier.p4_pos
#print axioms PathUAM.Classification.SmallFourier.p6_pos
#print axioms PathUAM.Classification.SmallFourier.p8_pos
