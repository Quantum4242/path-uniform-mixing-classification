import PathUAM.PathSmallEvenFourier

/-! Explicit finite rational checks of every physical mark for q=4,6,8.
The integral is on the actual phase closure by integral_coeff. -/
noncomputable section
open MeasureTheory
namespace PathUAM.Classification.SmallFourier

def rationalPair (m : ℕ) (i j : ℕ) : ℚ :=
  -(1+(-1:ℚ)^i*(-1:ℚ)^j)/(2*(2*(m:ℚ)+1))

def rationalTarget (m : ℕ) : EvenCorrection.Mark m → ℚ
  | .inl i => rationalPair m i.val i.val
  | .inr (.inl i) => rationalPair m i.val m
  | .inr (.inr (p,_)) => rationalPair m p.val.1.val p.val.2.val

theorem rational_pair_cast (m : ℕ) (i j : Fin (2*m+1)) :
    (rationalPair m i.val j.val:ℝ)=EvenSpectrum.pairMoment i j := by
  unfold rationalPair EvenSpectrum.pairMoment Spectrum.signMode
  push_cast
  ring

theorem rational_target_cast (m : ℕ) (x : EvenCorrection.Mark m) :
    (rationalTarget m x:ℝ)=EvenReadout.physicalTarget m x := by
  rcases x with i | (i | ⟨p,b⟩)
  · exact rational_pair_cast m (EvenSpectrum.positive m i) (EvenSpectrum.positive m i)
  · exact rational_pair_cast m (EvenSpectrum.positive m i) (EvenSpectrum.center m)
  · cases b <;> exact rational_pair_cast m (EvenSpectrum.positive m p.val.1)
      (EvenSpectrum.positive m p.val.2)

def check (m : ℕ) (P : Poly m) : Prop :=
    shortOK P 0=true ∧ coeff P 0=1 ∧
    ∀ x : EvenCorrection.Mark m, shortOK P (EvenMarks.code x)=true ∧
      coeff P (EvenMarks.code x)=rationalTarget m x

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem p4_check : check 1 p4 := by
  unfold check
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem p6_check : check 2 p6 := by
  unfold check
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem p8_check : check 3 p8 := by
  unfold check
  decide +kernel

theorem grid_of_poly (m : ℕ) (hm : 1≤m) (hsmall : m≤3) (P : Poly m)
    (hp : ∀ z : Phase.group (EvenParity.energy m),0<eval (EvenParity.energy m) P z)
    (hc : check m P) (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ≠0) :
    GridPathReadout.UniformGridMixing (2*m+1) (m*(m+1)+1) t0 δ := by
  let a := EvenParity.energy m
  let ρ := density a P
  have hf : ∀ v : Fin m → ℤ, OddMoments.weight v≤10 → Phase.freq a v=0 → v=0 :=
    small_even_relation_free m hm hsmall
  obtain ⟨h0,h1,hy⟩ := hc
  have hmass : EvenMarks.expectation m ρ=1 := by
    change (∫ z,eval a P z ∂Phase.law a)=1
    have H := integral_coeff a P 0 hf h0
    simpa only [cosine_zero,mul_one,h1,Rat.cast_one] using H
  have hmoment (x : EvenCorrection.Mark m) :
      EvenMarks.expectation m (ρ*EvenMarks.moment x)=EvenReadout.physicalTarget m x := by
    change (∫ z,eval a P z*Phase.cosine a (EvenMarks.code x) z ∂Phase.law a)=_
    rw [integral_coeff a P _ hf (hy x).1,(hy x).2,rational_target_cast]
  obtain ⟨k,j,w,hk,hw,hg⟩ := GridPathReadout.even_grid_moments m t0 δ hδ hd ρ _
    hp hmass hmoment
  exact GridPathReadout.even_uniform_grid_of_moments t0 δ j w hk hw hg

theorem even_grid_small (m : ℕ) (hm : 1≤m) (hsmall : m≤3)
    (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ≠0) :
    GridPathReadout.UniformGridMixing (2*m+1) (m*(m+1)+1) t0 δ := by
  have h : m=1 ∨ m=2 ∨ m=3 := by omega
  rcases h with rfl|rfl|rfl
  · exact grid_of_poly 1 (by decide) (by decide) p4 p4_pos p4_check t0 δ hδ hd
  · exact grid_of_poly 2 (by decide) (by decide) p6 p6_pos p6_check t0 δ hδ hd
  · exact grid_of_poly 3 (by decide) (by decide) p8 p8_pos p8_check t0 δ hδ hd

end PathUAM.Classification.SmallFourier
#print axioms PathUAM.Classification.SmallFourier.rational_pair_cast
#print axioms PathUAM.Classification.SmallFourier.rational_target_cast
#print axioms PathUAM.Classification.SmallFourier.p4_check
#print axioms PathUAM.Classification.SmallFourier.p6_check
#print axioms PathUAM.Classification.SmallFourier.p8_check
#print axioms PathUAM.Classification.SmallFourier.grid_of_poly
#print axioms PathUAM.Classification.SmallFourier.even_grid_small
