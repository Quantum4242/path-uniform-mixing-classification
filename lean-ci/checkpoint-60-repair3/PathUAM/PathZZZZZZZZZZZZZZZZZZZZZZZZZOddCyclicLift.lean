import PathUAM.PathZZZZZZZZZZZZZZZZZZZZZZZZConductorInventory
import PathUAM.PathZZZOddMoments

/-! Part I: the real Bohr-frequency relation yields a full inversion-even
integer cyclic array, with exactly twice the spectral weight. -/
namespace PathUAM.OddCyclicLift
open scoped BigOperators
open PathUAM.Localization PathUAM.Conductor385Closure PathUAM.OddMoments

local instance (m : ℕ) : NeZero (2*m+1) := ⟨by omega⟩

def idx (m : ℕ) (x : Fin m × Bool) : Fin (2*m+1) :=
  ⟨if x.2 then 2*m+1-(x.1.val+1) else x.1.val+1, by
    obtain ⟨i,b⟩ := x
    have hi := i.isLt
    cases b <;> simp <;> omega⟩

def lift (m : ℕ) (c : Fin m → ℤ) (j : Fin (2*m+1)) : ℤ :=
  if h : j.val ≤ m then
    if h0 : 0 < j.val then c ⟨j.val-1,by omega⟩ else 0
  else c ⟨2*m-j.val,by have := j.isLt; omega⟩

theorem idx_injective (m : ℕ) : Function.Injective (idx m) := by
  rintro ⟨i,b⟩ ⟨j,d⟩ h
  have he := congrArg Fin.val h
  have hi := i.isLt
  have hj := j.isLt
  cases b <;> cases d <;> simp [idx] at he ⊢ <;>
    first | exact Fin.ext (by omega) | omega

theorem lift_idx (m : ℕ) (c : Fin m → ℤ) (i : Fin m) (b : Bool) :
    lift m c (idx m (i,b)) = c i := by
  have hi := i.isLt
  cases b
  · have h₁ : (idx m (i,false)).val ≤ m := by simp [idx] <;> omega
    have h₂ : 0 < (idx m (i,false)).val := by simp [idx]
    simp only [lift,dif_pos h₁,dif_pos h₂]
    apply congrArg c
    apply Fin.ext
    simp [idx]
  · have h₁ : ¬ (idx m (i,true)).val ≤ m := by simp [idx] <;> omega
    simp only [lift,dif_neg h₁]
    apply congrArg c
    apply Fin.ext
    change 2*m-(2*m+1-(i.val+1)) = i.val
    omega

theorem idx_nonzero (m : ℕ) (x : Fin m × Bool) : (idx m x).val ≠ 0 := by
  obtain ⟨i,b⟩ := x
  have hi := i.isLt
  cases b <;> simp [idx] <;> omega

theorem idx_surj_nonzero (m : ℕ) (j : Fin (2*m+1)) (hj : j.val ≠ 0) :
    ∃ x, idx m x = j := by
  have hlt := j.isLt
  by_cases h : j.val ≤ m
  · refine ⟨(⟨j.val-1,by omega⟩,false),Fin.ext ?_⟩
    change j.val-1+1 = j.val
    omega
  · refine ⟨(⟨2*m-j.val,by omega⟩,true),Fin.ext ?_⟩
    change 2*m+1-(2*m-j.val+1) = j.val
    omega

theorem reflect_idx (m : ℕ) (i : Fin m) (b : Bool) :
    reflect (2*m+1) (idx m (i,b)) = idx m (i,!b) := by
  apply Fin.ext
  have hi := i.isLt
  have hp : 0 < (idx m (i,b)).val := by
    have := idx_nonzero m (i,b); omega
  have hlt := (idx m (i,b)).isLt
  change (2*m+1-(idx m (i,b)).val)%(2*m+1) = (idx m (i,!b)).val
  rw [Nat.mod_eq_of_lt (show 2*m+1-(idx m (i,b)).val < 2*m+1 by omega)]
  cases b <;> simp [idx] <;> omega

theorem lift_zero (m : ℕ) (c : Fin m → ℤ) : lift m c 0 = 0 := by
  simp [lift]

theorem lift_even (m : ℕ) (c : Fin m → ℤ) (j : Fin (2*m+1)) :
    lift m c (reflect (2*m+1) j) = lift m c j := by
  by_cases h : j.val = 0
  · have hj : j = 0 := Fin.ext h
    subst j
    have hr : reflect (2*m+1) (0 : Fin (2*m+1)) = 0 := by
      apply Fin.ext
      simp [reflect]
    rw [hr]
  · obtain ⟨⟨i,b⟩,rfl⟩ := idx_surj_nonzero m j h
    rw [reflect_idx,lift_idx,lift_idx]

def support (m : ℕ) (c : Fin m → ℤ) : Finset (Fin (2*m+1)) :=
  (Finset.univ.filter (fun i : Fin m => c i ≠ 0)).product (Finset.univ : Finset Bool) |>.image (idx m)

theorem mem_support (m : ℕ) (c : Fin m → ℤ) (j : Fin (2*m+1)) :
    j ∈ support m c ↔ lift m c j ≠ 0 := by
  classical
  constructor
  · intro h
    obtain ⟨⟨i,b⟩,hi,rfl⟩ := Finset.mem_image.mp h
    rw [lift_idx]
    exact (Finset.mem_filter.mp (Finset.mem_product.mp hi).1).2
  · intro h
    have hj : j.val ≠ 0 := by
      intro hz
      have he : j=0 := Fin.ext hz
      rw [he,lift_zero] at h
      exact h rfl
    obtain ⟨⟨i,b⟩,rfl⟩ := idx_surj_nonzero m j hj
    rw [lift_idx] at h
    exact Finset.mem_image.mpr ⟨(i,b),Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,Finset.mem_univ _⟩,rfl⟩

private theorem support_sum {G : Type*} [AddCommMonoid G]
    (m : ℕ) (c : Fin m → ℤ) (f : Fin (2*m+1) → G)
    (hz : ∀ i b, c i = 0 → f (idx m (i,b)) = 0) :
    (∑ j ∈ support m c, f j) = ∑ x : Fin m × Bool, f (idx m x) := by
  classical
  unfold support
  rw [Finset.sum_image (fun _ _ _ _ h => idx_injective m h)]
  apply Finset.sum_subset (Finset.subset_univ _)
  rintro ⟨i,b⟩ _ hn
  apply hz i b
  by_contra h
  exact hn (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,Finset.mem_univ _⟩)

theorem lift_weight (m : ℕ) (c : Fin m → ℤ) :
    (∑ j ∈ support m c, (lift m c j).natAbs) = 2*weight c := by
  rw [support_sum m c _ (by intro i b h; simp [lift_idx,h])]
  rw [Fintype.sum_prod_type]
  simp only [lift_idx,Fintype.sum_bool,weight,two_mul,Finset.sum_add_distrib]

set_option maxHeartbeats 2000000 in
theorem lift_relation (m : ℕ) (c : Fin m → ℤ) (h : Phase.freq (energy m) c = 0) :
    let w := Complex.exp (2*Real.pi*Complex.I / (2*m+1 : ℕ))
    (∑ j ∈ support m c, (lift m c j : ℂ)*w^j.val) = 0 := by
  let w := Complex.exp (2*Real.pi*Complex.I / (2*m+1 : ℕ))
  change (∑ j ∈ support m c, (lift m c j : ℂ)*w^j.val) = 0
  rw [support_sum m c _ (by intro i b hi; simp [lift_idx,hi])]
  rw [Fintype.sum_prod_type]
  have hz := congrArg Complex.ofReal h
  unfold Phase.freq at hz
  push_cast at hz
  have hpair : (∑ i : Fin m, (c i : ℂ)*(w^(i.val+1)+w^(2*m+1-(i.val+1)))) = 0 := by
    simpa only [paired_energy,w] using hz
  calc
    _ = ∑ i : Fin m, (c i : ℂ)*(w^(i.val+1)+w^(2*m+1-(i.val+1))) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [Fintype.sum_bool, lift_idx, mul_add] <;>
        first | rfl | exact add_comm _ _
    _ = 0 := hpair

/-- Actual Part I real spectral relations now satisfy the normalized
conductor inventory, without a caller-supplied cyclic or CRT array. -/
theorem real_block_inventory (m : ℕ) (c : Fin m → ℤ) (h3 : ¬ 3 ∣ 2*m+1)
    (hb : weight c ≤ 10) (hz : Phase.freq (energy m) c = 0)
    (t : Finset (Fin (2*m+1))) (ht : t ⊆ support m c)
    (hm : MinimalZero (fun j => (lift m c j : ℂ)*
      (Complex.exp (2*Real.pi*Complex.I / (2*m+1 : ℕ)))^j.val) t) :
    ∃ d g r : ℕ, ∃ E : Fin (2*m+1) → ℕ,
      (d.Prime ∨ d=35 ∨ d=55 ∨ d=65 ∨ d=85 ∨ d=77 ∨ d=91) ∧
      1 < d ∧ 2*m+1=g*d ∧ r<g ∧ Squarefree d ∧
      (∀ i ∈ t, i.val=r+g*E i) ∧ (∀ i ∈ t, E i<d) ∧
      (∀ i ∈ t, ∀ j ∈ t, E i=E j → i=j) ∧
      IsPrimitiveRoot ((Complex.exp (2*Real.pi*Complex.I / (2*m+1 : ℕ)))^g) d ∧
      MinimalZero (fun i => (lift m c i : ℂ)*
        ((Complex.exp (2*Real.pi*Complex.I / (2*m+1 : ℕ)))^g)^E i) t ∧
      (∀ p : ℕ, p.Prime → p ∣ d → ∃ i ∈ t, ∃ j ∈ t, E i % p ≠ E j % p) := by
  let w := Complex.exp (2*Real.pi*Complex.I / (2*m+1 : ℕ))
  have hw : IsPrimitiveRoot w (2*m+1) := Complex.isPrimitiveRoot_exp _ (by omega)
  have hf (p : ℕ) (hp : p.Prime) (hd : p ∣ 2*m+1) : 5 ≤ p := by
    by_contra h
    have hp2 := hp.two_le
    have hc : p=2 ∨ p=3 ∨ p=4 := by omega
    rcases hc with rfl|rfl|rfl
    · obtain ⟨k,hk⟩ := hd; omega
    · exact h3 hd
    · norm_num at hp
  apply PathUAM.ConductorInventory.block_inventory (2*m+1) (by omega) hw (lift m c) 1
    (Or.inl rfl) (lift_zero m c) (fun j => by rw [one_mul,lift_even])
    (support m c) t (mem_support m c) ht (lift_relation m c hz)
    (by rw [lift_weight]; omega) hm hf

#print axioms idx_injective
#print axioms lift_idx
#print axioms idx_nonzero
#print axioms idx_surj_nonzero
#print axioms reflect_idx
#print axioms lift_zero
#print axioms lift_even
#print axioms mem_support
#print axioms lift_weight
#print axioms lift_relation
#print axioms real_block_inventory
end PathUAM.OddCyclicLift
