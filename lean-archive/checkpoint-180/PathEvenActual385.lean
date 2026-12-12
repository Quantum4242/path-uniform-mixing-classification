import PathUAM.PathEven385Selected
import PathUAM.PathEvenActualZeroMask

/-! DP III §4.5: actual projective 385 exclusion via certified cyclic slices. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.Even385Selected
open EvenParity EvenProjective EvenBlockLocalization EvenMixedLocalization
open EvenLargeMixedCount Localization Conductor385Closure
variable {m : ℕ}

theorem actual_385_excluded (c : Fin m → ℤ) (g t : ℕ)
    (hn : modulus m=g*385) (ht : t<g)
    (h3 : ¬ 3∣modulus m) (hb : OddMoments.weight c≤10)
    (hz : Phase.freq (energy m) c=0)
    (C : Finset (Fin (modulus m))) (hC : C⊆support m c)
    (hm : MinimalZero (term m c) C) (hbig : 19≤C.card)
    (hres : ∀ i∈C,i.val%g=t)
    (hred : ∀ p : ℕ, p.Prime → p∣385 →
      ∃ i∈C, ∃ j∈C, i.val%(g*p)≠j.val%(g*p)) : False := by
  classical
  have hshape : Shape 385 C.card := Or.inr ⟨rfl,hbig⟩
  have hmix : ¬ Nat.Prime 385 := by decide
  have hcent := EvenCenterGeometry.large_block_central m c C hC g 385 t hn ht hres hb (by omega)
  have hall : allIn c g t :=
    EvenLargeCenter.large_mixed_all_in_coset m c h3 hb hz C hC hm 385 g t hn ht hshape hmix hres (by omega)
  have hlocal := localize_mixed m c h3 hb hz C hC hm 385 g t hn hshape hmix hres t
  have hw := EvenCosetTransport.reduced_root m g 385 hn (by decide)
  have hmass := full_coset_mass c g 385 t hn ht hall
  obtain ⟨S,hS,hcard,hs,hm'⟩ := selected_coset_transport c g 385 t hn ht C hC hm hres
  have h5 := selected_reduced g 385 t 5 hn ht C S hS (hred 5 (by decide) (by decide))
  have h7 := selected_reduced g 385 t 7 hn ht C S hS (hred 7 (by decide) (by decide))
  have h11 := selected_reduced g 385 t 11 hn ht C S hS (hred 11 (by decide) (by decide))
  rcases hcent with h|h
  · subst t
    let B := EvenCosetTransport.coeff m c g 385 0 hn ht
    have h0 : B 0=0 := EvenCosetTransport.central_zero_fixed m c g 385 hn ht 0 rfl
    have hsym : ∀ i, B (reflect 385 i)=1*B i := by
      intro i
      rw [one_mul]
      exact zero_coset_sym c g 385 hn ht (by decide) i
    have hz' := (EvenCosetTransport.coset_zero_iff m c g 385 0 hn ht).mp hlocal
    exact selected_excluded B hw 1 (Or.inl rfl) h0 hsym hz'
      (by change (∑ i, (EvenCosetTransport.coeff m c g 385 0 hn ht i).natAbs)≤20; rw [hmass]; omega)
      S hs hm' (by omega) h5 h7 h11
  · let B := EvenRecenter.centered m c g 192 t hn ht
    obtain ⟨T,_,hTcard,h0,ha,hz',hT,hmT,hR⟩ :=
      EvenHalfSelected.actual_half_selected m c g 192 t hn ht h hlocal S hs hm'
    have hsym : ∀ i, B (reflect 385 i)=(-1)*B i := by
      intro i
      simpa only [neg_one_mul] using ha i
    have hBmass : (∑ i,(B i).natAbs)≤20 := by
      change (∑ i,(EvenRecenter.centered m c g 192 t hn ht i).natAbs)≤20
      rw [EvenRecenter.centered_mass,← EvenCosetTransport.coset_mass,hmass]
      omega
    exact selected_excluded B hw (-1) (Or.inr rfl) h0 hsym hz' hBmass
      T hT hmT (by omega) (hR 5 (by decide) h5) (hR 7 (by decide) h7) (hR 11 (by decide) h11)

end PathUAM.Even385Selected
#print axioms PathUAM.Even385Selected.actual_385_excluded
