import PathUAM.PathNecessityCollision
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Exact cyclotomic identities for the two remaining forbidden
families. For even multipliers of 15 or 21, collision_six applies. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.Necessity
open Spectrum

private theorem root_re (p j : ℕ) :
    ((Complex.exp (2*Real.pi*Complex.I/(p:ℂ)))^j).re =
      Real.cos ((2*Real.pi/(p:ℝ))*(j:ℝ)) := by
  rw [← Complex.exp_nat_mul]
  have h : (j:ℂ)*(2*Real.pi*Complex.I/(p:ℂ)) =
      ((((2*Real.pi/(p:ℝ))*(j:ℝ)):ℝ):ℂ)*Complex.I := by
    push_cast
    ring
  rw [h,Complex.exp_ofReal_mul_I_re]

theorem cosine_fifth :
    Real.cos (Real.pi/5)-Real.cos (2*Real.pi/5)=1/2 := by
  let w := Complex.exp (2*Real.pi*Complex.I/(5:ℂ))
  have hw : IsPrimitiveRoot w 5 := Complex.isPrimitiveRoot_exp 5 (by decide)
  have h := congrArg Complex.re (hw.geom_sum_eq_zero (by decide))
  simp only [Finset.sum_range_succ, pow_zero,Complex.add_re,Complex.one_re,Complex.zero_re] at h
  dsimp only [w] at h
  simp only [root_re] at h
  norm_num at h
  have h2 : 2*Real.pi/5*2=Real.pi-Real.pi/5 := by ring
  have h3 : 2*Real.pi/5*3=Real.pi+Real.pi/5 := by ring
  have h4 : 2*Real.pi/5*4=2*Real.pi-2*Real.pi/5 := by ring
  rw [h2,h3,h4,Real.cos_pi_sub,add_comm Real.pi (Real.pi/5),Real.cos_add_pi,
    Real.cos_two_pi_sub] at h
  linarith

theorem cosine_seventh :
    Real.cos (Real.pi/7)-Real.cos (2*Real.pi/7)+Real.cos (3*Real.pi/7)=1/2 := by
  let w := Complex.exp (2*Real.pi*Complex.I/(7:ℂ))
  have hw : IsPrimitiveRoot w 7 := Complex.isPrimitiveRoot_exp 7 (by decide)
  have h := congrArg Complex.re (hw.geom_sum_eq_zero (by decide))
  simp only [Finset.sum_range_succ,pow_zero,Complex.add_re,Complex.one_re,Complex.zero_re] at h
  dsimp only [w] at h
  simp only [root_re] at h
  norm_num at h
  have h2 : 2*Real.pi/7*2=Real.pi-3*Real.pi/7 := by ring
  have h3 : 2*Real.pi/7*3=Real.pi-Real.pi/7 := by ring
  have h4 : 2*Real.pi/7*4=Real.pi+Real.pi/7 := by ring
  have h5 : 2*Real.pi/7*5=Real.pi+3*Real.pi/7 := by ring
  have h6 : 2*Real.pi/7*6=2*Real.pi-2*Real.pi/7 := by ring
  rw [h2,h3,h4,h5,h6,Real.cos_pi_sub,Real.cos_pi_sub,
    add_comm Real.pi (Real.pi/7),Real.cos_add_pi,
    add_comm Real.pi (3*Real.pi/7),Real.cos_add_pi,Real.cos_two_pi_sub] at h
  linarith

theorem collision_15_odd (k : ℕ) (hk : k%2=1) : Collision (15*k-1) := by
  have hkpos : 0<k := by omega
  have hk0 : (k:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hkpos)
  have hq : 15*k-1+1=15*k := by omega
  have hcast : ((15*k-1:ℕ):ℝ)+1=15*(k:ℝ) := by exact_mod_cast hq
  let r : Fin (15*k-1) := ⟨5*k-1,by omega⟩
  have hr : r.val+1=5*k := by dsimp [r]; omega
  have ar : angle r=Real.pi/3 := by
    unfold angle
    rw [hr,hcast]
    push_cast
    field_simp <;> ring
  let s : Fin (15*k-1) := ⟨9*k-1,by omega⟩
  have hs : s.val+1=9*k := by dsimp [s]; omega
  have angleS : angle s=3*Real.pi/5 := by
    unfold angle
    rw [hs,hcast]
    push_cast
    field_simp <;> ring
  let u : Fin (15*k-1) := ⟨2*k-1,by omega⟩
  have hu : u.val+1=2*k := by dsimp [u]; omega
  have au : angle u=2*Real.pi/15 := by
    unfold angle
    rw [hu,hcast]
    push_cast
    field_simp <;> ring
  let v : Fin (15*k-1) := ⟨7*k-1,by omega⟩
  have hv : v.val+1=7*k := by dsimp [v]; omega
  have av : angle v=7*Real.pi/15 := by
    unfold angle
    rw [hv,hcast]
    push_cast
    field_simp <;> ring
  refine ⟨r,s,u,v,?_,?_,?_,?_,?_⟩
  · intro e
    have H := congrArg Fin.val e
    omega
  · intro e
    have H := congrArg Fin.val e
    omega
  · unfold value
    rw [ar,angleS,au,av]
    have h := cosine_third (2*Real.pi/15)
    rw [show 2*Real.pi/15+Real.pi/3=7*Real.pi/15 by ring,
        show Real.pi/3-2*Real.pi/15=Real.pi/5 by ring] at h
    rw [Real.cos_pi_div_three,show 3*Real.pi/5=Real.pi-2*Real.pi/5 by ring,
      Real.cos_pi_sub]
    linarith only [h,cosine_fifth]
  · apply sign_pair_even
    omega
  · apply sign_pair_odd
    omega

theorem collision_21_odd (k : ℕ) (hk : k%2=1) : Collision (21*k-1) := by
  have hkpos : 0<k := by omega
  have hk0 : (k:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hkpos)
  have hq : 21*k-1+1=21*k := by omega
  have hcast : ((21*k-1:ℕ):ℝ)+1=21*(k:ℝ) := by exact_mod_cast hq
  let r : Fin (21*k-1) := ⟨3*k-1,by omega⟩
  have hr : r.val+1=3*k := by dsimp [r]; omega
  have ar : angle r=Real.pi/7 := by
    unfold angle
    rw [hr,hcast]
    push_cast
    field_simp <;> ring
  let s : Fin (21*k-1) := ⟨7*k-1,by omega⟩
  have hs : s.val+1=7*k := by dsimp [s]; omega
  have angleS : angle s=Real.pi/3 := by
    unfold angle
    rw [hs,hcast]
    push_cast
    field_simp <;> ring
  let u : Fin (21*k-1) := ⟨6*k-1,by omega⟩
  have hu : u.val+1=6*k := by dsimp [u]; omega
  have au : angle u=2*Real.pi/7 := by
    unfold angle
    rw [hu,hcast]
    push_cast
    field_simp <;> ring
  let v : Fin (21*k-1) := ⟨9*k-1,by omega⟩
  have hv : v.val+1=9*k := by dsimp [v]; omega
  have av : angle v=3*Real.pi/7 := by
    unfold angle
    rw [hv,hcast]
    push_cast
    field_simp <;> ring
  refine ⟨r,s,u,v,?_,?_,?_,?_,?_⟩
  · intro e
    have H := congrArg Fin.val e
    omega
  · intro e
    have H := congrArg Fin.val e
    omega
  · unfold value
    rw [ar,angleS,au,av]
    rw [Real.cos_pi_div_three]
    linarith only [cosine_seventh]
  · apply sign_pair_even
    omega
  · apply sign_pair_odd
    omega

end PathUAM.Necessity
#print axioms PathUAM.Necessity.cosine_fifth
#print axioms PathUAM.Necessity.cosine_seventh
#print axioms PathUAM.Necessity.collision_15_odd
#print axioms PathUAM.Necessity.collision_21_odd
