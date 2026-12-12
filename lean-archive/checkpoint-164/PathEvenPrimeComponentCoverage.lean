import PathUAM.PathEvenPrimeCanonicalComponent

/-! DP III §4.2. Global coverage of every nonzero pure-prime relation
by one canonical component or two disjoint canonical five components.
The sector restriction is explicit. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenPrimePairMass
open EvenParity EvenProjective EvenBlockLocalization EvenPrimePartition Localization
variable {m : ℕ}

def Component (c : Fin m → ℤ) (S : Finset (Fin m)) (p A : ℕ) : Prop :=
  ∃ (g r : ℕ) (hn : modulus m=g*p) (hr : r<g) (K : ℤ),
    p.Prime ∧ 5≤p ∧ 0<r ∧ 2*r<g ∧ 0<A ∧ K.natAbs=A ∧
    S.card=p ∧ (∀ i∈S,(c i).natAbs=A) ∧
    S=half (residue (modulus m) g r) ∧
    residue (modulus m) g r⊆support m c ∧
    (∀ i, (if i∈S then c i else 0)=primeUnit m p g r hn hr i*K)

theorem component_of_partition (c : Fin m → ℤ)
    (B : Finset (Finset (Fin (modulus m))))
    (hB : ∀ C∈B, C⊆support m c ∧ PrimeBlock m c C ∧ MinimalZero (term m c) C)
    (hR : ∀ C∈B, C.image (mirror m)∈B ∧ C.image (mirror m)≠C)
    (S : Finset (Fin m)) (hS : S∈B.image half) :
    ∃ p A, Component c S p A := by
  obtain ⟨p,g,r,A,hn,hr,K,h⟩ := canonical_component c B hB hR S hS
  exact ⟨p,A,g,r,hn,hr,K,h⟩

theorem component_stat (c : Fin m → ℤ) (S : Finset (Fin m)) (p A : ℕ)
    (h : Component c S p A) :
    p.Prime ∧ 5≤p ∧ 0<A ∧ S.card=p ∧ ∀ i∈S,(c i).natAbs=A := by
  obtain ⟨g,r,hn,hr,K,hp,h5,h0,h2,hA,hK,hcard,habs,he,hs,hv⟩ := h
  exact ⟨hp,h5,hA,hcard,habs⟩

theorem component_inside (c : Fin m → ℤ) (S U : Finset (Fin m)) (p A : ℕ)
    (h : Component c S p A) (hU : ∀ i, c i≠0 → i∈U) : S⊆U := by
  obtain ⟨_,_,hA,_,hcoef⟩ := component_stat c S p A h
  intro i hi
  apply hU
  intro hzero
  have ha := hcoef i hi
  simp [hzero] at ha
  omega

theorem pure_component_coverage (c : Fin m → ℤ)
    (U : Finset (Fin m)) (hU : ∀ i, c i≠0 → i∈U)
    (h3 : ¬3∣modulus m) (hb : OddMoments.weight c≤10)
    (hz : Phase.freq (energy m) c=0) (hpure : NoMixed m c)
    (hnz : ∃ i, c i≠0) :
    (∃ S, S⊆U ∧ (Component c S 5 1 ∨ Component c S 5 2 ∨ Component c S 7 1) ∧
      (∀ i, i∉S → c i=0)) ∨
    (∃ S T, S⊆U ∧ T⊆U ∧ Disjoint S T ∧ Component c S 5 1 ∧
      Component c T 5 1 ∧ (∀ i, i∉S → i∉T → c i=0)) := by
  classical
  obtain ⟨B,hB,hblocks,hcover,hdisj,hreflect⟩ :=
    paired_partition_minimal c h3 hb hz hpure
  let I := B.image half
  have hc : ∀ i, c i≠0 → ∃ S∈I, i∈S := by
    intro i hi
    obtain ⟨C,hC,hiC⟩ := partition_half_cover c B hcover i hi
    exact ⟨half C,Finset.mem_image.mpr ⟨C,hC,rfl⟩,hiC⟩
  obtain ⟨i,hi⟩ := hnz
  obtain ⟨S,hS,_⟩ := hc i hi
  rcases small_finset_split I ⟨S,hS⟩ (compressed_card_le_two B hB hreflect) with
    ⟨V,hV,hI⟩|⟨V,hV,W,hW,hVW,hI⟩
  · obtain ⟨p,A,hpA⟩ := component_of_partition c B hblocks hreflect V hV
    obtain ⟨hp,h5,hA,hcard,hcoef⟩ := component_stat c V p A hpA
    have hzero : ∀ j, j∉V → c j=0 := by
      intro j hj
      by_contra hn
      obtain ⟨T,hT,hjT⟩ := hc j hn
      rw [hI] at hT
      have he := Finset.mem_singleton.mp hT
      exact hj (he ▸ hjT)
    have hs := stat_single c V p A hcard hcoef hzero
    have hmass : (∑ i : Fin m,(c i).natAbs)≤10 := hb
    have hpa : p*A≤10 := by
      have H := stat_weight c p A 0 0 hs
      omega
    left
    refine ⟨V,component_inside c V U p A hpA hU,?_,hzero⟩
    rcases one_pair_shape p A hp h5 hA hpa with h|h|h
    · rcases h with ⟨rfl,rfl⟩; exact Or.inl hpA
    · rcases h with ⟨rfl,rfl⟩; exact Or.inr (Or.inr hpA)
    · rcases h with ⟨rfl,rfl⟩; exact Or.inr (Or.inl hpA)
  · obtain ⟨p,A,hpA⟩ := component_of_partition c B hblocks hreflect V hV
    obtain ⟨q,D,hqD⟩ := component_of_partition c B hblocks hreflect W hW
    obtain ⟨hp,h5,hA,hpc,ha⟩ := component_stat c V p A hpA
    obtain ⟨hq,hq5,hD,hqc,hd⟩ := component_stat c W q D hqD
    have hsep := compressed_disjoint B hdisj hreflect V W hV hW hVW
    have hzero : ∀ j, j∉V → j∉W → c j=0 := by
      intro j hjV hjW
      by_contra hn
      obtain ⟨T,hT,hjT⟩ := hc j hn
      rw [hI] at hT
      simp only [Finset.mem_insert,Finset.mem_singleton] at hT
      rcases hT with rfl|rfl
      · exact hjV hjT
      · exact hjW hjT
    have hs := stat_double c V W p A q D hpc hqc hsep ha hd hzero
    have hmass : (∑ i : Fin m,(c i).natAbs)≤10 := hb
    have hpa : p*A+q*D≤10 := by
      rw [← stat_weight c p A q D hs]
      exact hmass
    obtain ⟨rfl,rfl,rfl,rfl⟩ := two_pair_shape p q A D h5 hq5 hA hD hpa
    exact Or.inr ⟨V,W,component_inside c V U 5 1 hpA hU,
      component_inside c W U 5 1 hqD hU,hsep,hpA,hqD,hzero⟩

end PathUAM.EvenPrimePairMass
#print axioms PathUAM.EvenPrimePairMass.component_of_partition
#print axioms PathUAM.EvenPrimePairMass.component_stat
#print axioms PathUAM.EvenPrimePairMass.component_inside
#print axioms PathUAM.EvenPrimePairMass.pure_component_coverage
