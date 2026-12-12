import PathUAM.PathEvenGlobalCover

/-! Actual noncentral multiplicity with no divisibility hypothesis,
and finite cover aggregation (overlap is allowed). -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenGlobalCover
open EvenParity EvenProjective EvenBlockLocalization EvenMixedLocalization
open EvenLargeMixedCount EvenPrimePairMass Localization
variable {m : ℕ}

def Noncentral35 (c : Fin m → ℤ) : Prop :=
  ∃ g t,Block35 c g t ∧ 0<t ∧ 2*t≠g

theorem noncentral_count_unconditional (U : Finset (Fin m))
    (b : ℕ) (hU : ∀ i : Fin m,(i.val+1)%2=b → i∈U)
    (R : Finset (Fin m → ℤ))
    (hR : ∀ c∈R,Noncentral35 c ∧ OddMoments.weight c≤10 ∧
      ∀ i∈support m c,i.val%2=b) :
    R.card≤2*U.card := by
  classical
  by_cases hne : R.Nonempty
  · obtain ⟨c,hc⟩ := hne
    obtain ⟨⟨g,t,hB,ht0,hne⟩,hb,hpar⟩ := hR c hc
    obtain ⟨hn,_,_,_⟩ := noncentral_actual_labels U c g t b hB ht0 hne hb hpar hU
    apply EvenNoncentral35.noncentral_count U g hn R
    intro d hd
    obtain ⟨⟨g',t',hB',ht0',hne'⟩,hb',hpar'⟩ := hR d hd
    obtain ⟨hn',H,_,_⟩ := noncentral_actual_labels U d g' t' b hB' ht0' hne' hb' hpar' hU
    have he : g'=g := by omega
    subst g'
    exact H
  · have he : R=∅ := by
      by_contra hn
      exact hne (Finset.nonempty_iff_ne_empty.mpr hn)
    simp [he]

theorem noncentral_signature (c : Fin m → ℤ) (h : Noncentral35 c)
    (hb : OddMoments.weight c≤10) :
    OddMoments.weight c=10 ∧ (∀ i,(c i).natAbs≤1) := by
  obtain ⟨g,t,⟨C,⟨hC,hm,hd,hodd,hsq,hn,ht,hres,hred⟩,hbig⟩,ht0,hne⟩ := h
  obtain ⟨_,hw,hu,_⟩ := EvenNoncentral35.actual_noncentral_rectangle c g t hn ht0 ht hne hb C hC hm hbig hres
    (hred 5 (by decide) (by decide)) (hred 7 (by decide) (by decide))
  exact ⟨hw,hu⟩

/-- Finite cover counts may overcount a relation assigned to two valid
geometric classes; disjointness is not needed for an upper bound. -/
theorem cover_card {α : Type*} [DecidableEq α]
    (R : Finset α) {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (S : ι → Finset α) (N : ι → ℕ)
    (hcover : ∀ c∈R,∃ i∈I,c∈S i)
    (hN : ∀ i∈I,(S i).card≤N i) :
    R.card≤∑ i∈I,N i := by
  classical
  have hsub : R⊆I.biUnion S := by
    intro c hc
    obtain ⟨i,hi,hci⟩ := hcover c hc
    exact Finset.mem_biUnion.mpr ⟨i,hi,hci⟩
  calc
    R.card≤(I.biUnion S).card := Finset.card_le_card hsub
    _≤∑ i∈I,(S i).card := Finset.card_biUnion_le
    _≤∑ i∈I,N i := Finset.sum_le_sum hN

/-- Count the four pure families plus the noncentral mixed family.
Used as a subcover in the full weighted budget. -/
theorem pure_noncentral_count (U : Finset (Fin m)) (b : ℕ)
    (hU : ∀ i : Fin m,(i.val+1)%2=b → i∈U)
    (R : Finset (Fin m → ℤ))
    (hR : ∀ c∈R,(Single U c 5 1 ∨ Single U c 5 2 ∨ Single U c 7 1 ∨ Double U c ∨ Noncentral35 c) ∧
      OddMoments.weight c≤10 ∧ ∀ i∈support m c,i.val%2=b) :
    R.card≤4*(U.card/5)+2*(U.card/7)+4*((U.card/5).choose 2)+2*U.card := by
  classical
  let P : Fin 5 → Finset (Fin m → ℤ) := ![
    R.filter (fun c => Single U c 5 1),
    R.filter (fun c => Single U c 5 2),
    R.filter (fun c => Single U c 7 1),
    R.filter (fun c => Double U c),
    R.filter Noncentral35]
  let N : Fin 5 → ℕ := ![2*(U.card/5),2*(U.card/5),2*(U.card/7),4*((U.card/5).choose 2),2*U.card]
  have hC : ∀ c∈R,∃ i∈(Finset.univ : Finset (Fin 5)),c∈P i := by
    intro c hc
    rcases (hR c hc).1 with h|h|h|h|h
    · exact ⟨0,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hc,h⟩⟩
    · exact ⟨1,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hc,h⟩⟩
    · exact ⟨2,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hc,h⟩⟩
    · exact ⟨3,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hc,h⟩⟩
    · exact ⟨4,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hc,h⟩⟩
  have hN : ∀ i∈(Finset.univ : Finset (Fin 5)),(P i).card≤N i := by
    intro i _
    fin_cases i
    · exact single_count_unconditional U 5 1 (by decide) (by decide) _ (fun c hc => (Finset.mem_filter.mp hc).2)
    · exact single_count_unconditional U 5 2 (by decide) (by decide) _ (fun c hc => (Finset.mem_filter.mp hc).2)
    · exact single_count_unconditional U 7 1 (by decide) (by decide) _ (fun c hc => (Finset.mem_filter.mp hc).2)
    · exact double_count_unconditional U _ (fun c hc => (Finset.mem_filter.mp hc).2)
    · apply noncentral_count_unconditional U b hU
      intro c hc
      obtain ⟨hc',h⟩ := Finset.mem_filter.mp hc
      exact ⟨h,(hR c hc').2⟩
  have H := cover_card R Finset.univ P N hC hN
  norm_num [N,Fin.sum_univ_succ,Fin.succ] at H
  omega

end PathUAM.EvenGlobalCover
#print axioms PathUAM.EvenGlobalCover.noncentral_count_unconditional
#print axioms PathUAM.EvenGlobalCover.noncentral_signature
#print axioms PathUAM.EvenGlobalCover.cover_card
#print axioms PathUAM.EvenGlobalCover.pure_noncentral_count
