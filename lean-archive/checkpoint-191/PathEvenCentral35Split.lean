import PathUAM.PathEvenNoncentral35Actual
import PathUAM.PathEvenMixedLocalization

/-! DP III §4.4. Split an actual relation by a reflection-invariant
central coset. No assumption that the chosen block exhausts the
ambient support is made. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenCentral35
open EvenParity EvenProjective EvenBlockLocalization EvenMixedLocalization
open Localization
variable {m : ℕ}

def restrict (c : Fin m → ℤ) (g t : ℕ) : Fin m → ℤ :=
  fun i => if (idx m (i,false)).val%g=t then c i else 0

def remainder (c : Fin m → ℤ) (g t : ℕ) : Fin m → ℤ :=
  fun i => if (idx m (i,false)).val%g=t then 0 else c i

theorem central_residue_pair (g t : ℕ) (hn : modulus m=g*35)
    (ht : t<g) (hc : t=0 ∨ 2*t=g) (i : Fin m) :
    (idx m (i,false)).val%g=t ↔ (idx m (i,true)).val%g=t := by
  have hs : (idx m (i,false)).val+(idx m (i,true)).val=g*35 := by
    have hi := i.isLt
    change i.val+1+(modulus m-(i.val+1))=g*35
    have hlt : i.val+1≤modulus m := by unfold modulus; omega
    omega
  have hg : 0<g := by omega
  have H := congrArg (fun n : ℕ => n%g) hs
  rw [Nat.add_mod] at H
  have hzero : (g*35)%g=0 := by simp
  rw [hzero] at H
  rcases hc with h|h
  · subst t
    constructor
    · intro he
      rw [he,zero_add,Nat.mod_mod] at H
      exact H
    · intro he
      rw [he,add_zero,Nat.mod_mod] at H
      exact H
  · constructor
    · intro he
      have h0 : 0<t := by omega
      have hh := EvenNoncentral35.inverse_residue g 35 t _ _ hs h0 ht he
      omega
    · intro he
      have h0 : 0<t := by omega
      have hh := EvenNoncentral35.inverse_residue g 35 t _ _ (by omega) h0 ht he
      omega

theorem lift_restrict (c : Fin m → ℤ) (g t : ℕ)
    (hn : modulus m=g*35) (ht : t<g) (hc : t=0 ∨ 2*t=g)
    (j : Fin (modulus m)) :
    lift m (restrict c g t) j=if j.val%g=t then lift m c j else 0 := by
  by_cases h0 : j.val=0
  · rw [lift_fixed m _ j (Or.inl h0),lift_fixed m c j (Or.inl h0)]
    split <;> rfl
  by_cases hh : j.val=m+1
  · rw [lift_fixed m _ j (Or.inr hh),lift_fixed m c j (Or.inr hh)]
    split <;> rfl
  obtain ⟨⟨i,b⟩,rfl⟩ := idx_surj_nonfixed m j h0 hh
  rw [lift_idx,lift_idx]
  cases b
  · simp [restrict]
  · have he := central_residue_pair g t hn ht hc i
    by_cases hi : (idx m (i,false)).val%g=t
    · have hj := he.mp hi
      simp [restrict,hi,hj]
    · have hj : (idx m (i,true)).val%g≠t := fun e => hi (he.mpr e)
      simp [restrict,hi,hj]

theorem lift_remainder (c : Fin m → ℤ) (g t : ℕ)
    (hn : modulus m=g*35) (ht : t<g) (hc : t=0 ∨ 2*t=g)
    (j : Fin (modulus m)) :
    lift m (remainder c g t) j=if j.val%g=t then 0 else lift m c j := by
  by_cases h0 : j.val=0
  · rw [lift_fixed m _ j (Or.inl h0),lift_fixed m c j (Or.inl h0)]
    split <;> rfl
  by_cases hh : j.val=m+1
  · rw [lift_fixed m _ j (Or.inr hh),lift_fixed m c j (Or.inr hh)]
    split <;> rfl
  obtain ⟨⟨i,b⟩,rfl⟩ := idx_surj_nonfixed m j h0 hh
  rw [lift_idx,lift_idx]
  cases b
  · simp [remainder]
  · have he := central_residue_pair g t hn ht hc i
    by_cases hi : (idx m (i,false)).val%g=t
    · have hj := he.mp hi
      simp [remainder,hi,hj]
    · have hj : (idx m (i,true)).val%g≠t := fun e => hi (he.mpr e)
      simp [remainder,hi,hj]

theorem full_term_sum (c : Fin m → ℤ) :
    (∑ j : Fin (modulus m),term m c j)=∑ j∈support m c,term m c j := by
  classical
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  have hz : lift m c j=0 := by
    by_contra h
    exact hj ((mem_support m c j).mpr h)
  simp [term,hz]

theorem split_relation (c : Fin m → ℤ) (g t : ℕ)
    (hn : modulus m=g*35) (ht : t<g) (hc : t=0 ∨ 2*t=g)
    (hz : Phase.freq (energy m) c=0)
    (hl : (∑ j : Fin (modulus m),if j.val%g=t then term m c j else 0)=0) :
    Phase.freq (energy m) (restrict c g t)=0 ∧
    Phase.freq (energy m) (remainder c g t)=0 := by
  classical
  have hterm (j : Fin (modulus m)) :
      term m (restrict c g t) j=if j.val%g=t then term m c j else 0 := by
    unfold term
    rw [lift_restrict c g t hn ht hc j]
    split <;> simp
  have hrest (j : Fin (modulus m)) :
      term m (remainder c g t) j=if j.val%g=t then 0 else term m c j := by
    unfold term
    rw [lift_remainder c g t hn ht hc j]
    split <;> simp
  have hfull : (∑ j : Fin (modulus m),term m c j)=0 := by
    rw [full_term_sum]
    exact (lift_relation_iff m c).mpr hz
  have hr : (∑ j : Fin (modulus m),if j.val%g=t then 0 else term m c j)=0 := by
    have he : (∑ j : Fin (modulus m),term m c j)=
        (∑ j : Fin (modulus m),if j.val%g=t then term m c j else 0)+
        (∑ j : Fin (modulus m),if j.val%g=t then 0 else term m c j) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j.val%g=t <;> simp [h]
    rw [hfull,hl,zero_add] at he
    exact he.symm
  constructor
  · apply (lift_relation_iff m (restrict c g t)).mp
    rw [← full_term_sum]
    simpa only [hterm] using hl
  · apply (lift_relation_iff m (remainder c g t)).mp
    rw [← full_term_sum]
    simpa only [hrest] using hr

theorem split_weight (c : Fin m → ℤ) (g t : ℕ) :
    OddMoments.weight c=OddMoments.weight (restrict c g t)+
      OddMoments.weight (remainder c g t) := by
  unfold OddMoments.weight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : (idx m (i,false)).val%g=t <;> simp [restrict,remainder,h]

theorem split_assembly (c : Fin m → ℤ) (g t : ℕ) :
    c=restrict c g t+remainder c g t := by
  funext i
  by_cases h : (idx m (i,false)).val%g=t <;> simp [restrict,remainder,h]

theorem companion_budget (c : Fin m → ℤ) (g t : ℕ)
    (hn : modulus m=g*35) (ht : t<g) (hc : t=0 ∨ 2*t=g)
    (h3 : ¬3∣modulus m) (hb : OddMoments.weight c≤10)
    (hz : Phase.freq (energy m) c=0)
    (hl : (∑ j : Fin (modulus m),if j.val%g=t then term m c j else 0)=0)
    (ha : restrict c g t≠0) (hr : remainder c g t≠0) :
    OddMoments.weight (restrict c g t)=5 ∧
    OddMoments.weight (remainder c g t)=5 ∧ OddMoments.weight c=10 := by
  obtain ⟨hz1,hz2⟩ := split_relation c g t hn ht hc hz hl
  have H := split_weight c g t
  have h1 : 5≤OddMoments.weight (restrict c g t) := by
    by_contra! h
    exact ha (no_relation_le_four m (restrict c g t) h3 (by omega) hz1)
  have h2 : 5≤OddMoments.weight (remainder c g t) := by
    by_contra! h
    exact hr (no_relation_le_four m (remainder c g t) h3 (by omega) hz2)
  omega

end PathUAM.EvenCentral35
#print axioms PathUAM.EvenCentral35.central_residue_pair
#print axioms PathUAM.EvenCentral35.lift_restrict
#print axioms PathUAM.EvenCentral35.lift_remainder
#print axioms PathUAM.EvenCentral35.full_term_sum
#print axioms PathUAM.EvenCentral35.split_relation
#print axioms PathUAM.EvenCentral35.split_weight
#print axioms PathUAM.EvenCentral35.split_assembly
#print axioms PathUAM.EvenCentral35.companion_budget
