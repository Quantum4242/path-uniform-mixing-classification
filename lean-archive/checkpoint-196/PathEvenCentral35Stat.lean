import PathUAM.PathEvenCentral35CompanionActual
import PathUAM.PathEvenNoncentral35Coverage

/-! DP III §4.4. Absolute coefficient statistics, including zero,
unit and double coefficients. The statistic is an arbitrary function
on absolute values vanishing at zero; no density weights are assumed. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenCentral35
open EvenParity EvenProjective EvenLargeMixedCount Localization CosetArrayTransport
open Conductor385Closure
variable {m : ℕ}

theorem lift_stat (c : Fin m → ℤ) (f : ℕ → ℕ) (hf : f 0=0) :
    (∑ j∈support m c, f (lift m c j).natAbs)=2*(∑ i, f (c i).natAbs) := by
  classical
  have H : (∑ j∈support m c, f (lift m c j).natAbs)=
      ∑ x : Fin m × Bool, f (lift m c (idx m x)).natAbs := by
    unfold support
    rw [Finset.sum_image (fun _ _ _ _ he => idx_injective m he)]
    apply Finset.sum_subset (Finset.subset_univ _)
    rintro ⟨i,b⟩ _ h
    have hz : c i=0 := by
      by_contra hn
      exact h (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩,Finset.mem_univ _⟩)
    rw [lift_idx]
    cases b <;> simp [hz,hf]
  rw [H,Fintype.sum_prod_type]
  simp [lift_idx,Fintype.sum_bool,two_mul,Finset.sum_add_distrib]

theorem coset_stat (c : Fin m → ℤ) (g d t : ℕ)
    (hn : modulus m=g*d) (ht : t<g) (hs : allIn c g t)
    (f : ℕ → ℕ) (hf : f 0=0) :
    (∑ i : Fin d, f ((EvenCosetTransport.coeff m c g d t hn ht i).natAbs))=
      2*(∑ i, f (c i).natAbs) := by
  classical
  let E := embed (modulus m) g d t hn ht
  let D := (Finset.univ : Finset (Fin d)).image E
  have hE : Function.Injective E := embed_injective _ _ _ _ hn ht
  have hsub : support m c⊆D := by
    intro j hj
    obtain ⟨i,hi⟩ := embed_surjective_on _ _ _ _ hn ht j (hs j hj)
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩
  calc
    _ = ∑ j∈D, f (lift m c j).natAbs := by
      dsimp [D]
      rw [Finset.sum_image (fun _ _ _ _ he => hE he)]
      apply Finset.sum_congr rfl
      intro i _
      rw [EvenCosetTransport.coeff_abs]
    _ = ∑ j∈support m c,f (lift m c j).natAbs := by
      symm
      apply Finset.sum_subset hsub
      intro j _ hj
      have hz : lift m c j=0 := by
        by_contra hn
        exact hj ((mem_support m c j).mpr hn)
      simp [hz,hf]
    _ = _ := lift_stat c f hf

theorem restrict_allIn (c : Fin m → ℤ) (g t : ℕ)
    (hn : modulus m=g*35) (ht : t<g) (hc : t=0 ∨ 2*t=g) :
    allIn (restrict c g t) g t := by
  intro j hj
  have H := (mem_support m (restrict c g t) j).mp hj
  rw [lift_restrict c g t hn ht hc j] at H
  by_contra h
  exact H (if_neg h)

theorem restrict_coeff (c : Fin m → ℤ) (g t : ℕ)
    (hn : modulus m=g*35) (ht : t<g) (hc : t=0 ∨ 2*t=g) :
    EvenCosetTransport.coeff m (restrict c g t) g 35 t hn ht =
      EvenCosetTransport.coeff m c g 35 t hn ht := by
  funext i
  unfold EvenCosetTransport.coeff
  rw [lift_restrict c g t hn ht hc,if_pos]
  change (t+g*i.val)%g=t
  simp [Nat.add_mod,Nat.mod_eq_of_lt ht]

theorem centered_stat (c : Fin m → ℤ) (g t : ℕ)
    (hn : modulus m=g*35) (ht : t<g) (hs : allIn c g t)
    (f : ℕ → ℕ) (hf : f 0=0) :
    (∑ i : Fin 35, f ((EvenRecenter.centered m c g 17 t hn ht i).natAbs))=
      2*(∑ i, f (c i).natAbs) := by
  let E := Equiv.ofBijective _ (EvenRecenter.shift_bijective 17)
  have H := E.sum_comp (fun i => f ((EvenCosetTransport.coeff m c g 35 t hn ht i).natAbs))
  change (∑ i, f ((EvenRecenter.centered m c g 17 t hn ht i).natAbs))=
    ∑ i, f ((EvenCosetTransport.coeff m c g 35 t hn ht i).natAbs) at H
  exact H.trans (coset_stat c g 35 t hn ht hs f hf)

set_option maxHeartbeats 2000000 in
theorem sym_stat (B : Fin 35 → ℤ) {w : ℂ}
    (hw : IsPrimitiveRoot w 35)
    (hz : (∑ i, (B i:ℂ)*w^i.val)=0) (h0 : B 0=0)
    (ha : ∀ i, B (reflect 35 i)=B i)
    (f : ℕ → ℕ) (hf : f 0=0) :
    (∑ i, f (B i).natAbs)=2*(∑ i, f (symVec (axes B) i).natAbs) := by
  let A := fun i j => B (ResidueCoordinates.index 5 7 (i,j))
  let x := axes B
  obtain ⟨h00,hadd,hr,hc⟩ := normalized_sym 2 3 B (by decide) (by decide) (by decide) hw hz h0 ha
  change A 0 0=0 at h00
  change ∀ i j,A i j=A i 0+A 0 j at hadd
  change ∀ i,A (reflect 5 i) 0=A i 0 at hr
  change ∀ j,A 0 (reflect 7 j)=A 0 j at hc
  have hrow : (fun i => A i 0)=(![0,x.1,x.2.1,x.2.1,x.1] : Fin 5 → ℤ) := by
    funext i
    fin_cases i
    · exact h00
    · rfl
    · rfl
    · exact hr (2:Fin 5)
    · exact hr (1:Fin 5)
  have hcol : (fun j => A 0 j)=(![0,x.2.2.1,x.2.2.2.1,x.2.2.2.2,x.2.2.2.2,x.2.2.2.1,x.2.2.1] : Fin 7 → ℤ) := by
    funext j
    fin_cases j
    · exact h00
    · rfl
    · rfl
    · rfl
    · exact hc (3:Fin 7)
    · exact hc (2:Fin 7)
    · exact hc (1:Fin 7)
  let E := Equiv.ofBijective _ (ResidueCoordinates.index_bijective 5 7 (by decide))
  have H : (∑ i, f (B i).natAbs)=∑ i : Fin 5,∑ j : Fin 7,f (A i j).natAbs := by
    rw [← E.sum_comp (fun i => f (B i).natAbs),Fintype.sum_prod_type] <;> rfl
  rw [H]
  simp_rw [hadd,congrFun hrow,congrFun hcol]
  change _=2*(∑ i, f (symVec x i).natAbs)
  norm_num [symVec,Q35.fromAxes,Q35.lattice,Fin.sum_univ_succ,Fin.succ,hf] <;> omega

set_option maxHeartbeats 2000000 in
theorem anti_stat (B : Fin 35 → ℤ) {w : ℂ}
    (hw : IsPrimitiveRoot w 35)
    (hz : (∑ i, (B i:ℂ)*w^i.val)=0) (h0 : B 0=0)
    (ha : ∀ i, B (reflect 35 i)= -B i)
    (f : ℕ → ℕ) (hf : f 0=0) :
    (∑ i, f (B i).natAbs)=2*(∑ i, f (antiVec (axes B) i).natAbs) := by
  let A := fun i j => B (ResidueCoordinates.index 5 7 (i,j))
  let x := axes B
  obtain ⟨h00,hadd,hr,hc⟩ := EvenAntiTransport.normalized_anti 2 3 B (by decide) (by decide) (by decide) hw hz h0 ha
  change A 0 0=0 at h00
  change ∀ i j,A i j=A i 0+A 0 j at hadd
  change ∀ i,A (reflect 5 i) 0= -A i 0 at hr
  change ∀ j,A 0 (reflect 7 j)= -A 0 j at hc
  have hrow : (fun i => A i 0)=(![0,x.1,x.2.1,-x.2.1,-x.1] : Fin 5 → ℤ) := by
    funext i
    fin_cases i
    · exact h00
    · rfl
    · rfl
    · exact hr (2:Fin 5)
    · exact hr (1:Fin 5)
  have hcol : (fun j => A 0 j)=(![0,x.2.2.1,x.2.2.2.1,x.2.2.2.2,-x.2.2.2.2,-x.2.2.2.1,-x.2.2.1] : Fin 7 → ℤ) := by
    funext j
    fin_cases j
    · exact h00
    · rfl
    · rfl
    · rfl
    · exact hc (3:Fin 7)
    · exact hc (2:Fin 7)
    · exact hc (1:Fin 7)
  let E := Equiv.ofBijective _ (ResidueCoordinates.index_bijective 5 7 (by decide))
  have H : (∑ i, f (B i).natAbs)=∑ i : Fin 5,∑ j : Fin 7,f (A i j).natAbs := by
    rw [← E.sum_comp (fun i => f (B i).natAbs),Fintype.sum_prod_type] <;> rfl
  rw [H]
  simp_rw [hadd,congrFun hrow,congrFun hcol]
  change _=2*(∑ i, f (antiVec x i).natAbs)
  have hneg (u v : ℤ) : (-u+v).natAbs=(u-v).natAbs := by
    rw [show -u+v=-(u-v) by ring,Int.natAbs_neg]
  have hneg2 (u v : ℤ) : (-u+ -v).natAbs=(u+v).natAbs := by
    rw [show -u+ -v=-(u+v) by ring,Int.natAbs_neg]
  norm_num [antiVec,Fin.sum_univ_succ,Fin.succ,hf,hneg2,hneg,Int.natAbs_neg,← sub_eq_add_neg] <;> omega

end PathUAM.EvenCentral35
#print axioms PathUAM.EvenCentral35.lift_stat
#print axioms PathUAM.EvenCentral35.coset_stat
#print axioms PathUAM.EvenCentral35.restrict_allIn
#print axioms PathUAM.EvenCentral35.restrict_coeff
#print axioms PathUAM.EvenCentral35.centered_stat
#print axioms PathUAM.EvenCentral35.sym_stat
#print axioms PathUAM.EvenCentral35.anti_stat
