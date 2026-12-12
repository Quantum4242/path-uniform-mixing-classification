import PathUAM.PathEvenCentral35Closure
import PathUAM.PathEvenGlobalCounts
import PathUAM.PathEvenWeightedCover

/-! DP III §§4–5. Unconditional actual central multiplicities and the
six possible large mixed weight classes. All conductor spacings are
eliminated using their uniqueness, including empty families. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenGlobalCover
open EvenParity EvenProjective EvenBlockLocalization EvenMixedLocalization
open EvenCentral35 EvenLargeMixedCount EvenPrimePairMass Localization
variable {m : ℕ}

def SymFamily (c : Fin m → ℤ) : Prop :=
  ∃ (g : ℕ) (hn : modulus m=g*35) (hg : 0<g), SymData c g hn hg

def AntiFamily (c : Fin m → ℤ) : Prop :=
  ∃ (g t : ℕ) (hn : modulus m=g*35) (ht : t<g), 2*t=g ∧ AntiData c g t hn ht

def CompanionFamily (U : Finset (Fin m)) (c : Fin m → ℤ) : Prop :=
  ∃ (g : ℕ) (hn : modulus m=g*35) (hg : 0<g), CompanionData U c g hn hg

theorem sym_family_count (R : Finset (Fin m → ℤ)) (w k : ℕ)
    (hR : ∀ c∈R,SymFamily c ∧ physicalSignature c=(w,k)) :
    R.card≤(symClass w k).card := by
  classical
  by_cases hne : R.Nonempty
  · obtain ⟨c,hc⟩ := hne
    obtain ⟨g,hn,hg,_⟩ := (hR c hc).1
    apply sym_physical_count R g w k hn hg
    intro d hd
    obtain ⟨⟨g',hn',hg',hD⟩,hs⟩ := hR d hd
    have he : g'=g := by omega
    subst g'
    exact ⟨hD,hs⟩
  · have he : R=∅ := by
      by_contra h
      exact hne (Finset.nonempty_iff_ne_empty.mpr h)
    simp [he]

theorem anti_family_count (R : Finset (Fin m → ℤ))
    (hR : ∀ c∈R,AntiFamily c) : R.card≤24 := by
  classical
  by_cases hne : R.Nonempty
  · obtain ⟨c,hc⟩ := hne
    obtain ⟨g,t,hn,ht,hcent,_⟩ := hR c hc
    apply anti_physical_count R g t hn ht hcent
    intro d hd
    obtain ⟨g',t',hn',ht',hc',hD⟩ := hR d hd
    have he : g'=g := by omega
    subst g'
    have he' : t'=t := by omega
    subst t'
    exact hD
  · have he : R=∅ := by
      by_contra h
      exact hne (Finset.nonempty_iff_ne_empty.mpr h)
    simp [he]

theorem companion_family_count (U : Finset (Fin m)) (R : Finset (Fin m → ℤ))
    (hR : ∀ c∈R,CompanionFamily U c) : R.card≤4*(U.card/5) := by
  classical
  by_cases hne : R.Nonempty
  · obtain ⟨c,hc⟩ := hne
    obtain ⟨g,hn,hg,_⟩ := hR c hc
    apply actual_companion_count U g hn hg R
    intro d hd
    obtain ⟨g',hn',hg',hD⟩ := hR d hd
    have he : g'=g := by omega
    subst g'
    exact hD
  · have he : R=∅ := by
      by_contra h
      exact hne (Finset.nonempty_iff_ne_empty.mpr h)
    simp [he]

theorem sym_family_signature (c : Fin m → ℤ) (h : SymFamily c) :
    physicalSignature c=(5,5) ∨ physicalSignature c=(10,5) ∨
    physicalSignature c=(8,8) ∨ physicalSignature c=(9,9) ∨
    physicalSignature c=(10,10) ∨ physicalSignature c=(10,9) := by
  obtain ⟨g,hn,hg,hD⟩ := h
  rw [sym_physical_signature c g hn hg hD]
  exact sym_cover _ hD.2.2

theorem anti_family_signature (c : Fin m → ℤ) (h : AntiFamily c) :
    physicalSignature c=(10,9) := by
  obtain ⟨g,t,hn,ht,hcent,hD⟩ := h
  exact anti_physical_signature c g t hn ht hcent hD

theorem block35_family_cover (U : Finset (Fin m)) (c : Fin m → ℤ)
    (g t : ℕ) (h : Block35 c g t) (h3 : ¬3∣modulus m)
    (hb : OddMoments.weight c≤10) (hz : Phase.freq (energy m) c=0)
    (hU : ∀ i,c i≠0 → i∈U) :
    Noncentral35 c ∨ SymFamily c ∨ AntiFamily c ∨ CompanionFamily U c := by
  by_cases hc : t=0 ∨ 2*t=g
  · obtain ⟨hn,hg,ht,hd|hd|hd⟩ := central35_cover U c g t h hc h3 hb hz hU
    · exact Or.inr (Or.inl ⟨g,hn,hg,hd⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨g,t,hn,ht,hd⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨g,hn,hg,hd⟩))
  · exact Or.inl ⟨g,t,h,by omega,by omega⟩

theorem large_weight_cases (c : Fin m → ℤ) (r s : ℕ)
    (hshape : (r=2 ∧ s=5) ∨ (r=2 ∧ s=6) ∨ (r=2 ∧ s=8) ∨
      (r=3 ∧ s=5) ∨ (r=3 ∧ s=6))
    (h3 : ¬3∣modulus m) (hb : OddMoments.weight c≤10)
    (hz : Phase.freq (energy m) c=0) (h : LargeBlock c r s) :
    (r=2 ∧ s=5 ∧ OddMoments.weight c=7) ∨
    (r=2 ∧ s=5 ∧ OddMoments.weight c=10) ∨
    (r=2 ∧ s=6 ∧ OddMoments.weight c=8) ∨
    (r=2 ∧ s=8 ∧ OddMoments.weight c=10) ∨
    (r=3 ∧ s=5 ∧ OddMoments.weight c=8) ∨
    (r=3 ∧ s=6 ∧ OddMoments.weight c=9) := by
  obtain ⟨g,hn,hg,hall,L,hI,hW,hrec⟩ := actual_large_classify c r s hshape h3 hb hz h
  rcases hI with hI|hI|hI|hI|hI|hI
  · obtain ⟨hr,hs,hu,hv⟩ := hI
    have hr' : r=2 := by exact_mod_cast hr
    have hs' : s=5 := by exact_mod_cast hs
    have he : (OddMoments.weight c:ℤ)=10 := by
      rw [hW,hr,hs,hu,hv]
      norm_num [CentralMixed.baseline]
    omega
  · obtain ⟨hr,hs,hu,hv⟩ := hI
    have hr' : r=2 := by exact_mod_cast hr
    have hs' : s=5 := by exact_mod_cast hs
    have he : (OddMoments.weight c:ℤ)=7 := by
      rw [hW,hr,hs,hu,hv]
      norm_num [CentralMixed.baseline]
    omega
  · obtain ⟨hr,hs,hu,hv⟩ := hI
    have hr' : r=2 := by exact_mod_cast hr
    have hs' : s=6 := by exact_mod_cast hs
    have he : (OddMoments.weight c:ℤ)=8 := by
      rw [hW,hr,hs,hu,hv]
      norm_num [CentralMixed.baseline]
    omega
  · obtain ⟨hr,hs,hu,hv⟩ := hI
    have hr' : r=2 := by exact_mod_cast hr
    have hs' : s=8 := by exact_mod_cast hs
    have he : (OddMoments.weight c:ℤ)=10 := by
      rw [hW,hr,hs,hu,hv]
      norm_num [CentralMixed.baseline]
    omega
  · obtain ⟨hr,hs,hu,hv⟩ := hI
    have hr' : r=3 := by exact_mod_cast hr
    have hs' : s=5 := by exact_mod_cast hs
    have he : (OddMoments.weight c:ℤ)=8 := by
      rw [hW,hr,hs,hu,hv]
      norm_num [CentralMixed.baseline]
    omega
  · obtain ⟨hr,hs,hu,hv⟩ := hI
    have hr' : r=3 := by exact_mod_cast hr
    have hs' : s=6 := by exact_mod_cast hs
    have he : (OddMoments.weight c:ℤ)=9 := by
      rw [hW,hr,hs,hu,hv]
      norm_num [CentralMixed.baseline]
    omega

end PathUAM.EvenGlobalCover
#print axioms PathUAM.EvenGlobalCover.sym_family_count
#print axioms PathUAM.EvenGlobalCover.anti_family_count
#print axioms PathUAM.EvenGlobalCover.companion_family_count
#print axioms PathUAM.EvenGlobalCover.sym_family_signature
#print axioms PathUAM.EvenGlobalCover.anti_family_signature
#print axioms PathUAM.EvenGlobalCover.block35_family_cover
#print axioms PathUAM.EvenGlobalCover.large_weight_cases
