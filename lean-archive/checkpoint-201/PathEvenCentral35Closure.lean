import PathUAM.PathEvenGlobalCover
import PathUAM.PathEvenCentral35PhysicalCount

/-! DP III §4.4. Complete actual central relation decomposition
and companion multiplicity, retaining physical coefficients. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenGlobalCover
open EvenParity EvenProjective EvenBlockLocalization EvenMixedLocalization
open EvenCentral35 EvenLargeMixedCount EvenPrimePairMass Localization
variable {m : ℕ}

def CompanionData (U : Finset (Fin m)) (c : Fin m → ℤ) (g : ℕ)
    (hn : modulus m=g*35) (hg : 0<g) : Prop :=
  ∃ a b : Fin m → ℤ, SymData a g hn hg ∧
    physicalSignature a=(5,5) ∧ Single U b 5 1 ∧ c=a+b

theorem central35_cover (U : Finset (Fin m)) (c : Fin m → ℤ) (g t : ℕ)
    (h : Block35 c g t) (hc : t=0 ∨ 2*t=g)
    (h3 : ¬3∣modulus m) (hb : OddMoments.weight c≤10)
    (hz : Phase.freq (energy m) c=0)
    (hU : ∀ i,c i≠0 → i∈U) :
    ∃ (hn : modulus m=g*35) (hg : 0<g) (ht : t<g),
      SymData c g hn hg ∨ (2*t=g ∧ AntiData c g t hn ht) ∨
      CompanionData U c g hn hg := by
  obtain ⟨C,⟨hC,hm,hd,hodd,hsq,hn,ht,hres,hred⟩,hbig⟩ := h
  have hg : 0<g := by omega
  have hsh : Shape 35 C.card := Or.inl (Or.inr (Or.inl ⟨rfl,hbig⟩))
  have hlocal := localize_mixed m c h3 hb hz C hC hm 35 g t hn hsh (by decide) hres t
  have h5 := hred 5 (by decide) (by decide)
  have h7 := hred 7 (by decide) (by decide)
  have ha : restrict c g t≠0 := by
    obtain ⟨j,hj⟩ := hm.1
    have hL := (mem_support m c j).mp (hC hj)
    intro he
    have H := lift_restrict c g t hn ht hc j
    rw [if_pos (hres j hj),he] at H
    have hzero : lift m (0 : Fin m → ℤ) j=0 := by
      unfold lift
      split <;> simp
    exact hL (H.symm.trans hzero)
  have hs := split_assembly c g t
  refine ⟨hn,hg,ht,?_⟩
  rcases hc with rfl|hc
  · have hD := zero_restriction_data c g hn hg h3 hb hz C hC hm hbig hres h5 h7
    by_cases hr : remainder c g 0=0
    · left
      rw [hr,add_zero] at hs
      rw [hs]
      exact hD
    · right; right
      have ⟨hw,_,_⟩ := companion_budget c g 0 hn hg (Or.inl rfl) h3 hb hz hlocal ha hr
      have H := sym_physical_signature (restrict c g 0) g hn hg hD
      have hcat := hD.2.2
      have hsig := sym_cover _ hcat
      rw [← H] at hsig
      have hW : (physicalSignature (restrict c g 0)).1=5 := hw
      have hsig5 : physicalSignature (restrict c g 0)=(5,5) := by
        rcases hsig with h|h|h|h|h|h
        · exact h
        all_goals rw [h] at hW; omega
      exact ⟨restrict c g 0,remainder c g 0,hD,hsig5,
        actual_companion_single U c g hn hg h3 hU hb hz hlocal ha hr,hs⟩
  · have hD := half_restriction_data c g t hn ht hc h3 hb hz C hC hm hbig hres h5 h7
    have H := anti_physical_signature (restrict c g t) g t hn ht hc hD
    have hW : OddMoments.weight (restrict c g t)=10 := congrArg Prod.fst H
    have hr : remainder c g t=0 := by
      by_contra hne
      have ⟨hw,_,_⟩ := companion_budget c g t hn ht (Or.inr hc) h3 hb hz hlocal ha hne
      omega
    rw [hr,add_zero] at hs
    right; left
    exact ⟨hc,by rw [hs]; exact hD⟩

theorem actual_companion_count (U : Finset (Fin m)) (g : ℕ)
    (hn : modulus m=g*35) (hg : 0<g) (R : Finset (Fin m → ℤ))
    (hR : ∀ c∈R, CompanionData U c g hn hg) :
    R.card≤4*(U.card/5) := by
  classical
  let u (c : {x // x∈R}) : Fin m → ℤ := Classical.choose (hR c.val c.property)
  have H (c : {x // x∈R}) := Classical.choose_spec (hR c.val c.property)
  let A := R.attach.image u
  have hA : ∀ a∈A,SymData a g hn hg ∧ physicalSignature a=(5,5) := by
    intro a ha
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v,hu,hs,hv,he⟩ := H c
    exact ⟨hu,hs⟩
  have hcard := sym_physical_count A g 5 5 hn hg hA
  rw [sym_counts.1] at hcard
  apply companion_count U A R hcard
  intro c hc
  let x : {z // z∈R} := ⟨c,hc⟩
  obtain ⟨v,hu,hs,hv,he⟩ := H x
  exact ⟨u x,Finset.mem_image.mpr ⟨x,Finset.mem_attach _ _,rfl⟩,v,hv,he⟩

end PathUAM.EvenGlobalCover
#print axioms PathUAM.EvenGlobalCover.central35_cover
#print axioms PathUAM.EvenGlobalCover.actual_companion_count
