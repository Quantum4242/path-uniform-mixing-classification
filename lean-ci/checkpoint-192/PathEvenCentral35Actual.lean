import PathUAM.PathEvenCentral35AntiTransport
import PathUAM.PathEvenActualZeroMask
import PathUAM.PathEvenHalfSelected

/-! DP III §4.4: actual central coset classification without
assuming that the entire physical relation is in the selected coset. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenCentral35
open EvenParity EvenProjective EvenBlockLocalization EvenMixedLocalization
open EvenLargeMixedCount Localization Conductor385Closure
variable {m : ℕ}

theorem local_mass_le (c : Fin m → ℤ) (g d t : ℕ)
    (hn : modulus m=g*d) (ht : t<g) :
    (∑ i, (EvenCosetTransport.coeff m c g d t hn ht i).natAbs)≤2*OddMoments.weight c := by
  classical
  rw [EvenCosetTransport.coset_mass,← lift_weight m c]
  have he : (∑ j : Fin (modulus m), if j.val%g=t then (lift m c j).natAbs else 0)=
      ∑ j∈support m c, if j.val%g=t then (lift m c j).natAbs else 0 := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hz : lift m c j=0 := by
      by_contra h
      exact hj ((mem_support m c j).mpr h)
    simp [hz]
  rw [he]
  apply Finset.sum_le_sum
  intro j _
  split <;> omega

theorem actual_zero_catalog (c : Fin m → ℤ) (g : ℕ)
    (hn : modulus m=g*35) (hg : 0<g)
    (h3 : ¬ 3∣modulus m) (hb : OddMoments.weight c≤10)
    (hz : Phase.freq (energy m) c=0)
    (C : Finset (Fin (modulus m))) (hC : C⊆support m c)
    (hm : MinimalZero (term m c) C) (hbig : 10≤C.card)
    (hres : ∀ i∈C,i.val%g=0)
    (h5 : ∃ i∈C, ∃ j∈C,i.val%(g*5)≠j.val%(g*5))
    (h7 : ∃ i∈C, ∃ j∈C,i.val%(g*7)≠j.val%(g*7)) :
    axes (EvenCosetTransport.coeff m c g 35 0 hn hg)∈symCatalog := by
  let B := EvenCosetTransport.coeff m c g 35 0 hn hg
  have hsh : Shape 35 C.card := Or.inl (Or.inr (Or.inl ⟨rfl,hbig⟩))
  have hlocal := localize_mixed m c h3 hb hz C hC hm 35 g 0 hn hsh (by decide) hres 0
  have hw := EvenCosetTransport.reduced_root m g 35 hn (by decide)
  have hzero := (EvenCosetTransport.coset_zero_iff m c g 35 0 hn hg).mp hlocal
  have h0 : B 0=0 := EvenCosetTransport.central_zero_fixed m c g 35 hn hg 0 rfl
  have hsym := zero_coset_sym c g 35 hn hg (by decide)
  have hmass : (∑ i, |B i|)≤20 := by
    rw [← EvenAntiTransport.cast_mass]
    have H := local_mass_le c g 35 0 hn hg
    change (∑ i,(B i).natAbs)≤2*OddMoments.weight c at H
    exact_mod_cast (show (∑ i,(B i).natAbs)≤20 by omega)
  obtain ⟨S,hS,_,hs,hm'⟩ := selected_coset_transport c g 35 0 hn hg C hC hm hres
  exact actual_sym_catalog B hw hzero h0 hsym hmass S hs hm'
    (selected_reduced g 35 0 5 hn hg C S hS h5)
    (selected_reduced g 35 0 7 hn hg C S hS h7)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
theorem actual_half_catalog (c : Fin m → ℤ) (g t : ℕ)
    (hn : modulus m=g*35) (ht : t<g) (hcent : 2*t=g)
    (h3 : ¬ 3∣modulus m) (hb : OddMoments.weight c≤10)
    (hz : Phase.freq (energy m) c=0)
    (C : Finset (Fin (modulus m))) (hC : C⊆support m c)
    (hm : MinimalZero (term m c) C) (hbig : 10≤C.card)
    (hres : ∀ i∈C,i.val%g=t)
    (h5 : ∃ i∈C, ∃ j∈C,i.val%(g*5)≠j.val%(g*5))
    (h7 : ∃ i∈C, ∃ j∈C,i.val%(g*7)≠j.val%(g*7)) :
    axes (EvenRecenter.centered m c g 17 t hn ht)∈antiCatalog := by
  let B := EvenRecenter.centered m c g 17 t hn ht
  have hsh : Shape 35 C.card := Or.inl (Or.inr (Or.inl ⟨rfl,hbig⟩))
  have hlocal := localize_mixed m c h3 hb hz C hC hm 35 g t hn hsh (by decide) hres t
  have hw := EvenCosetTransport.reduced_root m g 35 hn (by decide)
  obtain ⟨S,hS,_,hs,hm'⟩ := selected_coset_transport c g 35 t hn ht C hC hm hres
  obtain ⟨T,_,_,h0,ha,hzero,hT,hmT,hR⟩ :=
    EvenHalfSelected.actual_half_selected m c g 17 t hn ht hcent hlocal S hs hm'
  have hmass : (∑ i, |B i|)≤20 := by
    rw [← EvenAntiTransport.cast_mass]
    have H := local_mass_le c g 35 t hn ht
    have H' := EvenRecenter.centered_mass m c g 17 t hn ht
    rw [← EvenCosetTransport.coset_mass m c g 35 t hn ht] at H'
    have hnat : (∑ i,(B i).natAbs)≤20 := H'.trans_le (H.trans (by omega))
    exact_mod_cast hnat
  exact actual_anti_catalog B hw hzero h0 ha hmass T hT hmT
    (hR 5 (by decide) (selected_reduced g 35 t 5 hn ht C S hS h5))
    (hR 7 (by decide) (selected_reduced g 35 t 7 hn ht C S hS h7))

end PathUAM.EvenCentral35
#print axioms PathUAM.EvenCentral35.local_mass_le
#print axioms PathUAM.EvenCentral35.actual_zero_catalog
#print axioms PathUAM.EvenCentral35.actual_half_catalog
