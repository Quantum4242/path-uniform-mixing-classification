import PathUAM.PathEvenPrimeSectorCount

/-! DP III §4.2: classify and count actual pure relations by their
observable mass and number of occupied physical coordinates. No
divisibility of the ambient modulus is assumed in the final bounds. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenPrimePairMass
open EvenParity EvenProjective EvenBlockLocalization EvenPrimePartition Localization
variable {m : ℕ}

def occupied (c : Fin m → ℤ) : ℕ :=
  ∑ i : Fin m, if (c i).natAbs=0 then 0 else 1

def Single (U : Finset (Fin m)) (c : Fin m → ℤ) (p A : ℕ) : Prop :=
  ∃ S, S⊆U ∧ Component c S p A ∧ ∀ i, i∉S → c i=0

def Double (U : Finset (Fin m)) (c : Fin m → ℤ) : Prop :=
  ∃ S T, S⊆U ∧ T⊆U ∧ Disjoint S T ∧ Component c S 5 1 ∧
    Component c T 5 1 ∧ ∀ i, i∉S → i∉T → c i=0

theorem single_signature (U : Finset (Fin m)) (c : Fin m → ℤ) (p A : ℕ)
    (h : Single U c p A) : OddMoments.weight c=p*A ∧ occupied c=p := by
  obtain ⟨S,hS,hC,hzero⟩ := h
  obtain ⟨_,_,hA,hcard,hcoef⟩ := component_stat c S p A hC
  have hs := stat_single c S p A hcard hcoef hzero
  constructor
  · simpa [OddMoments.weight] using hs id rfl
  · simpa [occupied,show A≠0 by omega] using
      hs (fun k => if k=0 then 0 else 1) (by simp)

theorem double_signature (U : Finset (Fin m)) (c : Fin m → ℤ)
    (h : Double U c) : OddMoments.weight c=10 ∧ occupied c=10 := by
  obtain ⟨S,T,hS,hT,hsep,hC,hD,hzero⟩ := h
  obtain ⟨_,_,_,hc,ha⟩ := component_stat c S 5 1 hC
  obtain ⟨_,_,_,hd,hb⟩ := component_stat c T 5 1 hD
  have hs := stat_double c S T 5 1 5 1 hc hd hsep ha hb hzero
  constructor
  · simpa [OddMoments.weight] using hs id rfl
  · simpa [occupied] using hs (fun k => if k=0 then 0 else 1) (by simp)

theorem single_or_double (U : Finset (Fin m)) (c : Fin m → ℤ)
    (hU : ∀ i, c i≠0 → i∈U) (h3 : ¬3∣modulus m)
    (hb : OddMoments.weight c≤10) (hz : Phase.freq (energy m) c=0)
    (hpure : NoMixed m c) (hnz : ∃ i, c i≠0) :
    Single U c 5 1 ∨ Single U c 5 2 ∨ Single U c 7 1 ∨ Double U c := by
  rcases pure_component_coverage c U hU h3 hb hz hpure hnz with h|h
  · obtain ⟨S,hS,hC,hzero⟩ := h
    rcases hC with hC|hC|hC
    · exact Or.inl ⟨S,hS,hC,hzero⟩
    · exact Or.inr (Or.inl ⟨S,hS,hC,hzero⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨S,hS,hC,hzero⟩))
  · exact Or.inr (Or.inr (Or.inr h))

/-- The mass and occupancy distinguish all four allowed shapes. -/
theorem signature_classify (U : Finset (Fin m)) (c : Fin m → ℤ)
    (h : Single U c 5 1 ∨ Single U c 5 2 ∨ Single U c 7 1 ∨ Double U c) :
    (OddMoments.weight c=5 ∧ occupied c=5 → Single U c 5 1) ∧
    (OddMoments.weight c=10 ∧ occupied c=5 → Single U c 5 2) ∧
    (OddMoments.weight c=7 ∧ occupied c=7 → Single U c 7 1) ∧
    (OddMoments.weight c=10 ∧ occupied c=10 → Double U c) := by
  rcases h with h|h|h|h
  · have H := single_signature U c 5 1 h
    norm_num at H
    exact ⟨fun _ => h,fun h' => by omega,fun h' => by omega,fun h' => by omega⟩
  · have H := single_signature U c 5 2 h
    norm_num at H
    exact ⟨fun h' => by omega,fun _ => h,fun h' => by omega,fun h' => by omega⟩
  · have H := single_signature U c 7 1 h
    norm_num at H
    exact ⟨fun h' => by omega,fun h' => by omega,fun _ => h,fun h' => by omega⟩
  · have H := double_signature U c h
    exact ⟨fun h' => by omega,fun h' => by omega,fun h' => by omega,fun _ => h⟩

/-- If the relevant prime does not divide the modulus, the class is
empty. Otherwise one common spacing works for every member. -/
theorem single_count_unconditional (U : Finset (Fin m)) (p A : ℕ)
    (hp : p.Prime) (hodd : p%2=1) (R : Finset (Fin m → ℤ))
    (hR : ∀ c∈R, Single U c p A) : R.card≤2*(U.card/p) := by
  classical
  by_cases h : R.Nonempty
  · obtain ⟨c,hc⟩ := h
    obtain ⟨S,_,hC,_⟩ := hR c hc
    obtain ⟨g,r,hn,hr,K,hrest⟩ := hC
    exact single_sector_count U p g A hp hodd hn R hR
  · have he : R=∅ := by
      by_contra hn
      exact h (Finset.nonempty_iff_ne_empty.mpr hn)
    simp [he]

theorem double_count_unconditional (U : Finset (Fin m))
    (R : Finset (Fin m → ℤ)) (hR : ∀ c∈R, Double U c) :
    R.card≤4*((U.card/5).choose 2) := by
  classical
  by_cases h : R.Nonempty
  · obtain ⟨c,hc⟩ := h
    obtain ⟨S,T,_,_,_,hC,_,_⟩ := hR c hc
    obtain ⟨g,r,hn,hr,K,hrest⟩ := hC
    exact double_sector_count U g hn R hR
  · have he : R=∅ := by
      by_contra hn
      exact h (Finset.nonempty_iff_ne_empty.mpr hn)
    simp [he]

/-- All four actual pure relation classes obey the integer versions of
the original multiplicity estimates. R is any finite family of actual
nonzero short pure relations in the sector U. -/
theorem pure_signature_counts (U : Finset (Fin m)) (R : Finset (Fin m → ℤ))
    (h3 : ¬3∣modulus m)
    (hR : ∀ c∈R, (∀ i, c i≠0 → i∈U) ∧ OddMoments.weight c≤10 ∧
      Phase.freq (energy m) c=0 ∧ NoMixed m c ∧ ∃ i, c i≠0) :
    (R.filter (fun c => OddMoments.weight c=5 ∧ occupied c=5)).card≤2*(U.card/5) ∧
    (R.filter (fun c => OddMoments.weight c=10 ∧ occupied c=5)).card≤2*(U.card/5) ∧
    (R.filter (fun c => OddMoments.weight c=7 ∧ occupied c=7)).card≤2*(U.card/7) ∧
    (R.filter (fun c => OddMoments.weight c=10 ∧ occupied c=10)).card≤4*((U.card/5).choose 2) := by
  classical
  have H (c : Fin m → ℤ) (hc : c∈R) := by
    obtain ⟨hU,hb,hz,hpure,hnz⟩ := hR c hc
    exact signature_classify U c (single_or_double U c hU h3 hb hz hpure hnz)
  refine ⟨?_,?_,?_,?_⟩
  · apply single_count_unconditional U 5 1 (by decide) (by decide)
    intro c hc
    obtain ⟨hm,hs⟩ := Finset.mem_filter.mp hc
    exact (H c hm).1 hs
  · apply single_count_unconditional U 5 2 (by decide) (by decide)
    intro c hc
    obtain ⟨hm,hs⟩ := Finset.mem_filter.mp hc
    exact (H c hm).2.1 hs
  · apply single_count_unconditional U 7 1 (by decide) (by decide)
    intro c hc
    obtain ⟨hm,hs⟩ := Finset.mem_filter.mp hc
    exact (H c hm).2.2.1 hs
  · apply double_count_unconditional U
    intro c hc
    obtain ⟨hm,hs⟩ := Finset.mem_filter.mp hc
    exact (H c hm).2.2.2 hs

end PathUAM.EvenPrimePairMass
#print axioms PathUAM.EvenPrimePairMass.single_signature
#print axioms PathUAM.EvenPrimePairMass.double_signature
#print axioms PathUAM.EvenPrimePairMass.single_or_double
#print axioms PathUAM.EvenPrimePairMass.signature_classify
#print axioms PathUAM.EvenPrimePairMass.single_count_unconditional
#print axioms PathUAM.EvenPrimePairMass.double_count_unconditional
#print axioms PathUAM.EvenPrimePairMass.pure_signature_counts
