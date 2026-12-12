import PathUAM.PathEvenPrimeCompressed

noncomputable section
open scoped BigOperators
namespace PathUAM.EvenPrimePairMass
open EvenParity EvenProjective EvenBlockLocalization EvenPrimePartition Localization
variable {m : ℕ}

/-- Exact statistics of a compressed partition with one or two blocks.
The sum of absolute coefficients is obtained by taking F = id. -/
def Stat (c : Fin m → ℤ) (p A q B : ℕ) : Prop :=
  ∀ F : ℕ → ℕ, F 0=0 →
    (∑ i : Fin m,F (c i).natAbs)=p*F A+q*F B

theorem stat_single (c : Fin m → ℤ) (S : Finset (Fin m)) (p A : ℕ)
    (hp : S.card=p) (ha : ∀ i∈S,(c i).natAbs=A)
    (hz : ∀ i, i∉S → c i=0) : Stat c p A 0 0 := by
  intro F hF
  have H := support_stat c S ∅ A 0 (by simp) ha (by simp)
    (fun i hi _ => hz i hi) F hF
  simpa [hp] using H

theorem stat_double (c : Fin m → ℤ) (S T : Finset (Fin m))
    (p A q B : ℕ) (hp : S.card=p) (hq : T.card=q)
    (hd : Disjoint S T)
    (ha : ∀ i∈S,(c i).natAbs=A) (hb : ∀ i∈T,(c i).natAbs=B)
    (hz : ∀ i, i∉S → i∉T → c i=0) : Stat c p A q B := by
  intro F hF
  simpa [hp,hq] using support_stat c S T A B hd ha hb hz F hF

theorem stat_weight (c : Fin m → ℤ) (p A q B : ℕ)
    (h : Stat c p A q B) :
    (∑ i : Fin m,(c i).natAbs)=p*A+q*B := by
  exact h id rfl

/-- A nonempty finset of cardinality at most two is a singleton
or a pair of distinct elements. -/
theorem small_finset_split {α : Type*} [DecidableEq α]
    (I : Finset α) (hI : I.Nonempty) (hc : I.card≤2) :
    (∃ S∈I, I={S}) ∨ (∃ S∈I, ∃ T∈I, S≠T ∧ I={S,T}) := by
  obtain ⟨S,hS⟩ := hI
  by_cases h : (I.erase S).Nonempty
  · obtain ⟨T,hT⟩ := h
    have hTS := (Finset.mem_erase.mp hT).1
    have hTI := (Finset.mem_erase.mp hT).2
    have hsub : {S,T} ⊆ I := by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact hS
      · exact hTI
    have he : ({S,T} : Finset α)=I :=
      Finset.eq_of_subset_of_card_le hsub (by simpa [hTS.symm] using hc)
    exact Or.inr ⟨S,hS,T,hTI,hTS.symm,he.symm⟩
  · have he : I={S} := by
      ext x
      constructor
      · intro hx
        by_cases hxS : x=S
        · simpa [hxS]
        · exact (h ⟨x,Finset.mem_erase.mpr ⟨hxS,hx⟩⟩).elim
      · intro hx
        have hxS := Finset.mem_singleton.mp hx
        simpa [hxS] using hS
    exact Or.inl ⟨S,hS,he⟩

/-- The four pure-prime absolute coefficient histograms in DP III 4.2.
This statement makes the absolute weight bound explicit. -/
theorem pure_histogram (c : Fin m → ℤ)
    (h3 : ¬3∣modulus m) (hb : OddMoments.weight c≤10)
    (hmass : (∑ i : Fin m,(c i).natAbs)≤10)
    (hz : Phase.freq (energy m) c=0) (hpure : NoMixed m c)
    (hnz : ∃ i, c i≠0) :
    Stat c 5 1 0 0 ∨ Stat c 5 2 0 0 ∨
      Stat c 7 1 0 0 ∨ Stat c 5 1 5 1 := by
  classical
  obtain ⟨B,hB,hblocks,hcover,hdisj,hreflect⟩ :=
    paired_partition m c h3 hb hz hpure
  let I := B.image half
  have hc : ∀ i, c i≠0 → ∃ S∈I, i∈S := by
    intro i hi
    obtain ⟨C,hC,hiC⟩ := partition_half_cover c B hcover i hi
    exact ⟨half C,Finset.mem_image.mpr ⟨C,hC,rfl⟩,hiC⟩
  obtain ⟨i,hi⟩ := hnz
  obtain ⟨S,hS,_⟩ := hc i hi
  rcases small_finset_split I ⟨S,hS⟩ (compressed_card_le_two B hB hreflect) with
    ⟨U,hU,hI⟩|⟨U,hU,V,hV,hUV,hI⟩
  · obtain ⟨p,A,hp,h5,hA,hcard,hcoef⟩ := compressed_block_stat c B hblocks U hU
    have hzero : ∀ j, j∉U → c j=0 := by
      intro j hj
      by_contra hn
      obtain ⟨T,hT,hjT⟩ := hc j hn
      rw [hI] at hT
      have he := Finset.mem_singleton.mp hT
      exact hj (he ▸ hjT)
    have hs := stat_single c U p A hcard hcoef hzero
    have hpa : p*A≤10 := by
      have H := stat_weight c p A 0 0 hs
      omega
    rcases one_pair_shape p A hp h5 hA hpa with h|h|h
    · rcases h with ⟨rfl,rfl⟩
      exact Or.inl hs
    · rcases h with ⟨rfl,rfl⟩
      exact Or.inr (Or.inr (Or.inl hs))
    · rcases h with ⟨rfl,rfl⟩
      exact Or.inr (Or.inl hs)
  · obtain ⟨p,A,hp,h5,hA,hpc,ha⟩ := compressed_block_stat c B hblocks U hU
    obtain ⟨q,D,hq,hq5,hD,hqc,hd⟩ := compressed_block_stat c B hblocks V hV
    have hzero : ∀ j, j∉U → j∉V → c j=0 := by
      intro j hjU hjV
      by_contra hn
      obtain ⟨T,hT,hjT⟩ := hc j hn
      rw [hI] at hT
      simp only [Finset.mem_insert,Finset.mem_singleton] at hT
      rcases hT with rfl|rfl
      · exact hjU hjT
      · exact hjV hjT
    have hs := stat_double c U V p A q D hpc hqc
      (compressed_disjoint B hdisj hreflect U V hU hV hUV) ha hd hzero
    have hpa : p*A+q*D≤10 := by
      rw [← stat_weight c p A q D hs]
      exact hmass
    obtain ⟨rfl,rfl,rfl,rfl⟩ := two_pair_shape p q A D h5 hq5 hA hD hpa
    exact Or.inr (Or.inr (Or.inr hs))

end PathUAM.EvenPrimePairMass
#print axioms PathUAM.EvenPrimePairMass.stat_single
#print axioms PathUAM.EvenPrimePairMass.stat_double
#print axioms PathUAM.EvenPrimePairMass.stat_weight
#print axioms PathUAM.EvenPrimePairMass.small_finset_split
#print axioms PathUAM.EvenPrimePairMass.pure_histogram
