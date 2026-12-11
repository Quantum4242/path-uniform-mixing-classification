import PathUAM.PathZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZTypeICount

/-! DP I §3.4: actual active labels, the one/two component alternative,
and the charge restriction on the two-component branch. This module
uses the real spectral component budget rather than assuming a partition. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.ComponentCases
open OddMoments FreeMoments OddCyclicLift ComponentDecomposition
open BlockLocalization

noncomputable def labels (m g : ℕ) (c : Fin m → ℤ) : Finset ℕ := by
  classical
  exact (Finset.range g).filter (fun r => component m g r c ≠ 0)

theorem label_spec (m g r : ℕ) (c : Fin m → ℤ) :
    r ∈ labels m g c ↔ r < g ∧ component m g r c ≠ 0 := by
  classical
  simp [labels]

/-- A nonzero entry forces its own canonical label to be active. -/
theorem entry_label (m g : ℕ) (hg : 0 < g) (c : Fin m → ℤ)
    (i : Fin m) (hi : c i ≠ 0) : fold g (i.val+1) ∈ labels m g c := by
  apply (label_spec m g _ c).mpr
  refine ⟨lt_of_le_of_lt (min_le_left _ _) (Nat.mod_lt _ hg),?_⟩
  intro he
  have h := congrFun he i
  exact hi (by simpa [component] using h)

/-- The set of active labels is nonempty for a nonzero vector. -/
theorem labels_nonempty (m g : ℕ) (hg : 0 < g) (c : Fin m → ℤ)
    (hc : c ≠ 0) : (labels m g c).Nonempty := by
  classical
  have h : ∃ i, c i ≠ 0 := by
    by_contra! h
    exact hc (funext h)
  obtain ⟨i,hi⟩ := h
  exact ⟨_,entry_label m g hg c i hi⟩

/-- An active canonical label is at most half the odd quotient. -/
theorem label_half (m g r : ℕ) (hg : 0 < g) (hodd : g%2=1)
    (c : Fin m → ℤ) (hr : r ∈ labels m g c) : 2*r < g := by
  classical
  have hn := ((label_spec m g r c).mp hr).2
  have h : ∃ i, component m g r c i ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  obtain ⟨i,hi⟩ := h
  have he : fold g (i.val+1)=r := by
    by_contra hne
    exact hi (by simp [component,hne])
  have ht := Nat.mod_lt (i.val+1) hg
  have h1 : r ≤ (i.val+1)%g := by rw [← he]; exact min_le_left _ _
  have h2 : r ≤ g-(i.val+1)%g := by rw [← he]; exact min_le_right _ _
  omega

/-- The actual vector is its sole component when there is one label. -/
theorem one_component (m g r : ℕ) (hg : 0 < g) (c : Fin m → ℤ)
    (h : labels m g c = {r}) : component m g r c = c := by
  funext i
  by_cases hi : c i = 0
  · simp [component,hi]
  · have ht := entry_label m g hg c i hi
    rw [h,Finset.mem_singleton] at ht
    simp [component,ht]

/-- Sum of charges over the active labels, with all zero labels removed. -/
theorem charge_labels (m g : ℕ) (hg : 0 < g) (c : Fin m → ℤ) :
    (∑ r ∈ labels m g c, charge (component m g r c)) = charge c := by
  classical
  have h := component_statistic m g hg c id rfl
  change (∑ r ∈ Finset.range g, charge (component m g r c)) = charge c at h
  rw [← h]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro r hr hn
  have h0 : component m g r c = 0 := by
    by_contra hh
    exact hn ((label_spec m g r c).mpr ⟨Finset.mem_range.mp hr,hh⟩)
  simp [h0,charge]

/-- The exact one- or two-label alternative for a genuine nonzero
short relation localized to the 35-coset fibers. -/
theorem active_cases (m g : ℕ) (c : Fin m → ℤ) (hg : 0 < g)
    (hn : 2*m+1=g*35) (h3 : ¬ 3 ∣ 2*m+1) (hb : weight c≤10)
    (hc : c≠0)
    (hz : ∀ t : ℕ, (∑ j ∈ support m c, if j.val%g=t then term m c j else 0)=0) :
    (∃ r ∈ labels m g c, labels m g c={r} ∧ component m g r c=c) ∨
    (∃ r s : ℕ, r≠s ∧ labels m g c={r,s} ∧
      weight (component m g r c)=5 ∧ weight (component m g s c)=5) := by
  classical
  obtain ⟨hcard,htwo⟩ := component_budget m g c hg hn h3 hb hz
  change (labels m g c).card≤2 at hcard
  change (labels m g c).card=2 → ∀ r ∈ labels m g c,
    weight (component m g r c)=5 at htwo
  have hp := Finset.card_pos.mpr (labels_nonempty m g hg c hc)
  have hcases : (labels m g c).card=1 ∨ (labels m g c).card=2 := by omega
  rcases hcases with h|h
  · obtain ⟨r,hr⟩ := Finset.card_eq_one.mp h
    exact Or.inl ⟨r,by rw [hr]; simp,hr,one_component m g r hg c hr⟩
  · obtain ⟨r,hr⟩ := labels_nonempty m g hg c hc
    have he : ((labels m g c).erase r).card=1 := by
      rw [Finset.card_erase_of_mem hr,h]
    obtain ⟨s,hs⟩ := Finset.card_eq_one.mp he
    have hse : s ∈ (labels m g c).erase r := by rw [hs]; simp
    have hrs : r≠s := Ne.symm (Finset.mem_erase.mp hse).1
    have hs0 := (Finset.mem_erase.mp hse).2
    have heq : labels m g c={r,s} := by
      calc
        labels m g c = insert r ((labels m g c).erase r) := (Finset.insert_erase hr).symm
        _ = {r,s} := by rw [hs]
    exact Or.inr ⟨r,s,hrs,heq,htwo h r hr,htwo h s hs0⟩

/-- Every active weight-five component has charge ±5, or (only at the
center) ±1. All hypotheses are inherited from the actual relation. -/
theorem short_charge (m g r : ℕ) (c : Fin m → ℤ) (hg : 0 < g)
    (hn : 2*m+1=g*35) (hr : r ∈ labels m g c)
    (hw : weight (component m g r c)=5)
    (hz : ∀ t : ℕ, (∑ j ∈ support m c, if j.val%g=t then term m c j else 0)=0) :
    (charge (component m g r c)=5 ∨ charge (component m g r c)= -5) ∨
    (r=0 ∧ (charge (component m g r c)=1 ∨ charge (component m g r c)= -1)) := by
  by_cases h0 : r=0
  · subst r
    obtain ⟨_,hq,_⟩ := Central35Dilate.central35_short m g hn hg _
      (Central35Dilate.zero_component_central m g hg c) (by omega) (by omega)
      (component_zero m g 35 0 c hg hn hz)
    rcases hq with h|h|h|h
    · exact Or.inr ⟨rfl,Or.inl h⟩
    · exact Or.inr ⟨rfl,Or.inr h⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  · have hodd : g%2=1 := by omega
    obtain ⟨j,A,hA,_,hQ,_⟩ := Noncentral35Transport.actual_short m g r hn
      (by omega) (label_half m g r hg hodd c hr) c (hz r) (by omega) (by omega)
    left
    rcases hA with hA|hA <;> rw [hA] at hQ <;> norm_num at hQ
    · exact Or.inl hQ
    · exact Or.inr hQ

/-- Two active components of length five must have opposite ±5 charges.
In particular the central axis-difference components of charge ±1 cannot
occur in this branch. No shape of the original vector is postulated. -/
theorem two_opposite (m g r s : ℕ) (c : Fin m → ℤ) (hg : 0 < g)
    (hn : 2*m+1=g*35) (hne : r≠s) (hlabels : labels m g c={r,s})
    (hr : weight (component m g r c)=5) (hs : weight (component m g s c)=5)
    (hQ : charge c=0 ∨ charge c=2)
    (hz : ∀ t : ℕ, (∑ j ∈ support m c, if j.val%g=t then term m c j else 0)=0) :
    (charge (component m g r c)=5 ∧ charge (component m g s c)= -5) ∨
    (charge (component m g r c)= -5 ∧ charge (component m g s c)=5) := by
  classical
  have hR : r ∈ labels m g c := by rw [hlabels]; simp
  have hS : s ∈ labels m g c := by rw [hlabels]; simp
  have hqr := short_charge m g r c hg hn hR hr hz
  have hqs := short_charge m g s c hg hn hS hs hz
  have hsum := charge_labels m g hg c
  rw [hlabels,Finset.sum_insert (by simpa using hne),Finset.sum_singleton] at hsum
  have hsumQ : charge (component m g r c)+charge (component m g s c)=0 ∨
      charge (component m g r c)+charge (component m g s c)=2 := by rw [hsum]; exact hQ
  rcases hqr with hqr|⟨hr0,hqr⟩
  · have hqs' : charge (component m g s c)=1 ∨ charge (component m g s c)= -1 ∨
        charge (component m g s c)=5 ∨ charge (component m g s c)= -5 := by
      rcases hqs with h|⟨_,h⟩
      · exact Or.inr (Or.inr h)
      · rcases h with h|h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    exact Component35Short.two_component_charge _ _ hqr hqs' hsumQ
  · rcases hqs with hqs|⟨hs0,_⟩
    · rcases hqr with hqr|hqr <;> rcases hqs with hqs|hqs <;> omega
    · exact (hne (hr0.trans hs0.symm)).elim

#print axioms label_spec
#print axioms entry_label
#print axioms labels_nonempty
#print axioms label_half
#print axioms one_component
#print axioms charge_labels
#print axioms active_cases
#print axioms short_charge
#print axioms two_opposite
end PathUAM.ComponentCases
