import PathUAM.PathEvenPatternSymmetry

/-! DP III §5. Every integer vector of weight at most two has a unique
signed mark, or is zero. This identifies the actual full signed cost with
the permutation-invariant ball cost. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenMarkCoverage
open EvenCorrection EvenMarks EvenPatternSymmetry
variable {n : ℕ}

private theorem mass_le (v : Vec n) (S : Finset (Fin n)) :
    (∑ i ∈ S, (v i).natAbs) ≤ OddMoments.weight v := by
  unfold OddMoments.weight
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (by intros; omega)

private theorem abs_pos (z : ℤ) (h : z ≠ 0) : 0 < z.natAbs := by omega

private theorem pair_mass (v : Vec n) (i j : Fin n) (h : i ≠ j)
    (hi : v i ≠ 0) (hj : v j ≠ 0) (hw : OddMoments.weight v ≤ 2) :
    (v i).natAbs = 1 ∧ (v j).natAbs = 1 := by
  classical
  have hp := mass_le v ({i,j} : Finset (Fin n))
  simp [h] at hp
  have h1 := abs_pos _ hi
  have h2 := abs_pos _ hj
  omega

private theorem pair_rest (v : Vec n) (i j k : Fin n) (h : i ≠ j)
    (hki : k ≠ i) (hkj : k ≠ j) (hi : v i ≠ 0) (hj : v j ≠ 0)
    (hw : OddMoments.weight v ≤ 2) : v k = 0 := by
  classical
  have hp := mass_le v ({k,i,j} : Finset (Fin n))
  simp [h,hki,hkj] at hp
  have h1 := abs_pos _ hi
  have h2 := abs_pos _ hj
  omega

private theorem ordered_pair (v : Vec n) (i j : Fin n) (hij : i < j)
    (hi : v i ≠ 0) (hj : v j ≠ 0) (hw : OddMoments.weight v ≤ 2) :
    ∃ x : Mark n, v = code x ∨ v = -code x := by
  classical
  have hne := ne_of_lt hij
  obtain ⟨h1,h2⟩ := pair_mass v i j hne hi hj hw
  have hrest (k : Fin n) (hki : k ≠ i) (hkj : k ≠ j) :=
    pair_rest v i j k hne hki hkj hi hj hw
  let p : Pair n := ⟨(i,j),hij⟩
  have hs : v i = 1 ∨ v i = -1 := by omega
  have ht : v j = 1 ∨ v j = -1 := by omega
  rcases hs with hs | hs <;> rcases ht with ht | ht
  · refine ⟨.inr (.inr (p,false)),Or.inl ?_⟩
    funext k
    by_cases hki : k = i
    · subst k; simp [code,p,OddMoments.unit,Pi.add_apply,hne,hs]
    by_cases hkj : k = j
    · subst k; simp [code,p,OddMoments.unit,Pi.add_apply,hne,Ne.symm hne,ht]
    simp [code,p,OddMoments.unit,Pi.add_apply,hki,hkj,hrest k hki hkj]
  · refine ⟨.inr (.inr (p,true)),Or.inl ?_⟩
    funext k
    by_cases hki : k = i
    · subst k; simp [code,p,OddMoments.unit,Pi.sub_apply,hne,hs]
    by_cases hkj : k = j
    · subst k; simp [code,p,OddMoments.unit,Pi.sub_apply,Ne.symm hne,ht]
    simp [code,p,OddMoments.unit,Pi.sub_apply,hki,hkj,hrest k hki hkj]
  · refine ⟨.inr (.inr (p,true)),Or.inr ?_⟩
    funext k
    by_cases hki : k = i
    · subst k; simp [code,p,OddMoments.unit,Pi.sub_apply,Pi.neg_apply,hne,hs]
    by_cases hkj : k = j
    · subst k; simp [code,p,OddMoments.unit,Pi.sub_apply,Pi.neg_apply,Ne.symm hne,ht]
    simp [code,p,OddMoments.unit,Pi.sub_apply,Pi.neg_apply,hki,hkj,hrest k hki hkj]
  · refine ⟨.inr (.inr (p,false)),Or.inr ?_⟩
    funext k
    by_cases hki : k = i
    · subst k; simp [code,p,OddMoments.unit,Pi.add_apply,Pi.neg_apply,hne,hs]
    by_cases hkj : k = j
    · subst k; simp [code,p,OddMoments.unit,Pi.add_apply,Pi.neg_apply,Ne.symm hne,ht]
    simp [code,p,OddMoments.unit,Pi.add_apply,Pi.neg_apply,hki,hkj,hrest k hki hkj]

theorem coverage (v : Vec n) (hw : OddMoments.weight v ≤ 2) :
    v = 0 ∨ ∃ x : Mark n, v = code x ∨ v = -code x := by
  classical
  by_cases hzero : v = 0
  · exact Or.inl hzero
  right
  have hsome : ∃ i : Fin n, v i ≠ 0 := by
    by_contra h
    push_neg at h
    apply hzero
    funext i
    exact h i
  obtain ⟨i,hi⟩ := hsome
  by_cases htwo : ∃ j : Fin n, j ≠ i ∧ v j ≠ 0
  · obtain ⟨j,hji,hj⟩ := htwo
    rcases lt_or_gt_of_ne hji with h | h
    · exact ordered_pair v j i h hj hi hw
    · exact ordered_pair v i j h hi hj hw
  · push_neg at htwo
    have hm := mass_le v ({i} : Finset (Fin n))
    simp at hm
    have hvals : v i = 1 ∨ v i = -1 ∨ v i = 2 ∨ v i = -2 := by omega
    rcases hvals with h | h | h | h
    · refine ⟨.inr (.inl i),Or.inl ?_⟩
      funext k
      by_cases hk : k=i
      · subst k; simp [code,OddMoments.unit,h]
      · simp [code,OddMoments.unit,hk,htwo k hk]
    · refine ⟨.inr (.inl i),Or.inr ?_⟩
      funext k
      by_cases hk : k=i
      · subst k; simp [code,OddMoments.unit,Pi.neg_apply,h]
      · simp [code,OddMoments.unit,Pi.neg_apply,hk,htwo k hk]
    · refine ⟨.inl i,Or.inl ?_⟩
      funext k
      by_cases hk : k=i
      · subst k; simp [code,OddMoments.unit,Pi.add_apply,h]
      · simp [code,OddMoments.unit,Pi.add_apply,hk,htwo k hk]
    · refine ⟨.inl i,Or.inr ?_⟩
      funext k
      by_cases hk : k=i
      · subst k; simp [code,OddMoments.unit,Pi.add_apply,Pi.neg_apply,h]
      · simp [code,OddMoments.unit,Pi.add_apply,Pi.neg_apply,hk,htwo k hk]

def signedCode : Option (Mark n × Bool) → Vec n
  | none => 0
  | some (x,false) => code x
  | some (x,true) => -code x

theorem signedCode_injective : Function.Injective (@signedCode n) := by
  intro x y h
  rcases x with _ | ⟨x,b⟩ <;> rcases y with _ | ⟨y,d⟩
  · rfl
  · cases d
    · exact False.elim (code_ne_zero y h.symm)
    · exact False.elim (code_ne_zero y (by simpa [signedCode] using h.symm))
  · cases b
    · exact False.elim (code_ne_zero x h)
    · exact False.elim (code_ne_zero x (by simpa [signedCode] using h))
  · cases b <;> cases d
    · have he := code_injective h; subst y; rfl
    · exact False.elim (code_not_neg x y h)
    · exact False.elim (code_not_neg y x h.symm)
    · have he : code x=code y := neg_injective h
      have he' := code_injective he; subst y; rfl

theorem signedCode_weight (x : Option (Mark n × Bool)) :
    OddMoments.weight (signedCode x) ≤ 2 := by
  rcases x with _ | ⟨x,b⟩
  · simp [signedCode,OddMoments.weight]
  · cases b
    · exact code_weight x
    · simpa [signedCode,OddMoments.weight,Pi.neg_apply] using code_weight x

theorem image_signedCode : (Finset.univ.image (@signedCode n)) = radiusBall n 2 := by
  classical
  ext v
  rw [mem_radiusBall,Finset.mem_image]
  constructor
  · rintro ⟨x,_,rfl⟩
    exact signedCode_weight x
  · intro hv
    rcases coverage v hv with hv | ⟨x,hv | hv⟩
    · exact ⟨none,Finset.mem_univ _,hv.symm⟩
    · exact ⟨some (x,false),Finset.mem_univ _,hv.symm⟩
    · exact ⟨some (x,true),Finset.mem_univ _,hv.symm⟩

theorem sum_signedCode (f : Vec n → ℝ) :
    (∑ v ∈ radiusBall n 2, f v) = f 0 + ∑ x : Mark n, (f (code x)+f (-code x)) := by
  classical
  rw [← image_signedCode,Finset.sum_image (signedCode_injective.injOn)]
  simp [Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool,signedCode]

theorem fullCost_eq_ballCost (b : Bool) (c : Vec n) :
    EvenSignedCost.fullCost b c = ballCost b c := by
  unfold ballCost EvenSignedCost.fullCost
  rw [sum_signedCode]

theorem fullCost_move (e : Equiv.Perm (Fin n)) (s : Fin n → Bool) (b : Bool) (c : Vec n) :
    EvenSignedCost.fullCost b (move e s c) = EvenSignedCost.fullCost b c := by
  simp only [fullCost_eq_ballCost,ballCost_move]

end PathUAM.EvenMarkCoverage
#print axioms PathUAM.EvenMarkCoverage.coverage
#print axioms PathUAM.EvenMarkCoverage.signedCode_injective
#print axioms PathUAM.EvenMarkCoverage.signedCode_weight
#print axioms PathUAM.EvenMarkCoverage.image_signedCode
#print axioms PathUAM.EvenMarkCoverage.sum_signedCode
#print axioms PathUAM.EvenMarkCoverage.fullCost_eq_ballCost
#print axioms PathUAM.EvenMarkCoverage.fullCost_move
