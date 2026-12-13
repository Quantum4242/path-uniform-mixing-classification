import PathUAM.PathZSpectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The negative direction in Kang (arXiv:2609.14463v1, S2--S3).
This module isolates the frequency collision from the separate
forced-coherence proof. No unproved necessity statement is assumed globally. -/
noncomputable section
open MeasureTheory
namespace PathUAM.Necessity
open Spectrum

def coherence {N : ℕ} (μ : Measure ℝ) (r s : Fin N) : ℝ :=
  ∫ t, Real.cos (t*(value r-value s)) ∂μ

def Forced {N : ℕ} (μ : Measure ℝ) : Prop :=
  ∀ r s : Fin N, coherence μ r s=targetGram r s

def Collision (N : ℕ) : Prop :=
  ∃ r s u v : Fin N, r≠s ∧ u≠v ∧
    value r-value s=value u-value v ∧
    signMode r*signMode s=1 ∧ signMode u*signMode v= -1

theorem collision_excludes_forced {N : ℕ} (hN : 0<N) (hc : Collision N)
    (μ : Measure ℝ) : ¬Forced (N := N) μ := by
  rintro hf
  obtain ⟨r,s,u,v,hrs,huv,hgap,hplus,hminus⟩ := hc
  have he : coherence μ r s=coherence μ u v := by unfold coherence; rw [hgap]
  rw [hf r s,hf u v] at he
  unfold targetGram delta at he
  rw [if_neg hrs,if_neg huv,hplus,hminus] at he
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  field_simp at he <;> norm_num at he

theorem sign_pair_even {N : ℕ} (r s : Fin N)
    (h : (r.val+s.val)%2=0) : signMode r*signMode s=1 := by
  unfold signMode
  rw [← pow_add,show r.val+s.val=2*((r.val+s.val)/2) by omega,pow_mul]
  norm_num

theorem sign_pair_odd {N : ℕ} (r s : Fin N)
    (h : (r.val+s.val)%2=1) : signMode r*signMode s= -1 := by
  unfold signMode
  rw [← pow_add,show r.val+s.val=2*((r.val+s.val)/2)+1 by omega,pow_add,pow_mul]
  norm_num

theorem cosine_third (x : ℝ) :
    Real.cos x-Real.cos (x+Real.pi/3)=Real.cos (Real.pi/3-x) := by
  rw [Real.cos_add,Real.cos_sub,Real.cos_pi_div_three]
  ring

/-- The explicit Kang collision for every modulus q=6m, m≥2. -/
theorem collision_six (m : ℕ) (hm : 2≤m) : Collision (6*m-1) := by
  let k : ℕ := if m%2=0 then 1 else 2
  have hk : 1≤k ∧ k≤2 := by dsimp [k]; split <;> omega
  have ho : (m+k)%2=1 := by
    dsimp [k]
    split <;> omega
  let r : Fin (6*m-1) := ⟨k-1,by omega⟩
  let s : Fin (6*m-1) := ⟨2*m+k-1,by omega⟩
  let u : Fin (6*m-1) := ⟨2*m-k-1,by omega⟩
  let v : Fin (6*m-1) := ⟨3*m-1,by omega⟩
  have hr : r.val+1=k := by dsimp [r]; omega
  have hs : s.val+1=2*m+k := by dsimp [s]; omega
  have hu : u.val+1=2*m-k := by dsimp [u]; omega
  have hv : v.val+1=3*m := by dsimp [v]; omega
  have hq : 6*m-1+1=6*m := by omega
  have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast (show m≠0 by omega)
  have hmk : k≤2*m := by omega
  let x : ℝ := (k:ℝ)*Real.pi/(6*(m:ℝ))
  have ar : angle r=x := by
    unfold angle
    dsimp only [x]
    rw [hr]
    have hcast : ((6*m-1:ℕ):ℝ)+1=6*(m:ℝ) := by exact_mod_cast hq
    rw [hcast] <;> push_cast <;> ring
  have hangleS : angle s=x+Real.pi/3 := by
    unfold angle
    dsimp only [x]
    rw [hs]
    have hcast : ((6*m-1:ℕ):ℝ)+1=6*(m:ℝ) := by exact_mod_cast hq
    rw [hcast]
    push_cast
    field_simp
    <;> ring
  have au : angle u=Real.pi/3-x := by
    unfold angle
    dsimp only [x]
    rw [hu]
    have hcast : ((6*m-1:ℕ):ℝ)+1=6*(m:ℝ) := by exact_mod_cast hq
    rw [hcast]
    push_cast [Nat.cast_sub hmk]
    field_simp
    <;> ring
  have av : angle v=Real.pi/2 := by
    unfold angle
    rw [hv]
    have hcast : ((6*m-1:ℕ):ℝ)+1=6*(m:ℝ) := by exact_mod_cast hq
    rw [hcast]
    push_cast
    field_simp
    <;> ring
  refine ⟨r,s,u,v,?_,?_,?_,?_,?_⟩
  · intro e
    have H := congrArg Fin.val e
    omega
  · intro e
    have H := congrArg Fin.val e
    omega
  · unfold value
    rw [ar,hangleS,au,av,Real.cos_pi_div_two]
    linarith only [cosine_third x]
  · apply sign_pair_even
    omega
  · apply sign_pair_odd
    omega

end PathUAM.Necessity
#print axioms PathUAM.Necessity.collision_excludes_forced
#print axioms PathUAM.Necessity.sign_pair_even
#print axioms PathUAM.Necessity.sign_pair_odd
#print axioms PathUAM.Necessity.cosine_third
#print axioms PathUAM.Necessity.collision_six
