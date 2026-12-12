import PathUAM.PathEvenActualZeroMask
import PathUAM.PathEvenHalfSelected

/-! DP III §4.3. Exclude actual half-turn large mixed blocks. The
midpoint permutation is applied to the selected block as well as to
the entire coefficient vector, retaining genuine reduction witnesses. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenLargeMixedCount
open EvenParity EvenProjective EvenBlockLocalization EvenMixedLocalization
open Localization CosetArrayTransport Conductor385Closure
variable {m : ℕ}

theorem half_large_excluded (c : Fin m → ℤ) (g r s t : ℕ)
    (hn : modulus m=g*((2*r+1)*(2*s+1))) (ht : t<g) (hcent : 2*t=g)
    (hshape : (r=2 ∧ s=5) ∨ (r=2 ∧ s=6) ∨ (r=2 ∧ s=8) ∨
      (r=3 ∧ s=5) ∨ (r=3 ∧ s=6))
    (hb : OddMoments.weight c≤10) (hall : allIn c g t)
    (hz : (∑ j : Fin (modulus m), if j.val%g=t then (lift m c j:ℂ)*root m^j.val else 0)=0)
    (C : Finset (Fin (modulus m))) (hsub : C⊆support m c)
    (hm : MinimalZero (term m c) C)
    (hredp : ∃ i∈C, ∃ j∈C, i.val%(g*(2*r+1))≠j.val%(g*(2*r+1)))
    (hredq : ∃ i∈C, ∃ j∈C, i.val%(g*(2*s+1))≠j.val%(g*(2*s+1))) : False := by
  classical
  rcases hshape with h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h
  · let B := EvenRecenter.centered m c g 27 t hn ht
    have hw := EvenCosetTransport.reduced_root m g 55 hn (by decide)
    obtain ⟨S,hS,_,hs,hm'⟩ := selected_coset_transport c g 55 t hn ht C hsub hm
      (fun j hj => hall j (hsub hj))
    have hrp := selected_reduced g 55 t 5 hn ht C S hS hredp
    have hrq := selected_reduced g 55 t 11 hn ht C S hS hredq
    obtain ⟨T,_,_,h0,ha,hz',hT,hmT,hred⟩ :=
      EvenHalfSelected.actual_half_selected m c g 27 t hn ht hcent hz S hs hm'
    have hmass := full_coset_mass c g 55 t hn ht hall
    rw [EvenCosetTransport.coset_mass] at hmass
    have hB : (∑ i, |B i|)≤20 := by
      rw [← EvenAntiTransport.cast_mass]
      change ((∑ i, (EvenRecenter.centered m c g 27 t hn ht i).natAbs : ℕ):ℤ)≤20
      rw [EvenRecenter.centered_mass,hmass]
      exact_mod_cast (show 2*OddMoments.weight c≤20 by omega)
    exact EvenSelectedAxis.selected_anti_excluded 2 5 B (by decide) (by decide)
      (by decide) hw hz' h0 ha (by decide) hB T hT hmT
      (hred 5 (by decide) hrp) (hred 11 (by decide) hrq)
  · let B := EvenRecenter.centered m c g 32 t hn ht
    have hw := EvenCosetTransport.reduced_root m g 65 hn (by decide)
    obtain ⟨S,hS,_,hs,hm'⟩ := selected_coset_transport c g 65 t hn ht C hsub hm
      (fun j hj => hall j (hsub hj))
    have hrp := selected_reduced g 65 t 5 hn ht C S hS hredp
    have hrq := selected_reduced g 65 t 13 hn ht C S hS hredq
    obtain ⟨T,_,_,h0,ha,hz',hT,hmT,hred⟩ :=
      EvenHalfSelected.actual_half_selected m c g 32 t hn ht hcent hz S hs hm'
    have hmass := full_coset_mass c g 65 t hn ht hall
    rw [EvenCosetTransport.coset_mass] at hmass
    have hB : (∑ i, |B i|)≤20 := by
      rw [← EvenAntiTransport.cast_mass]
      change ((∑ i, (EvenRecenter.centered m c g 32 t hn ht i).natAbs : ℕ):ℤ)≤20
      rw [EvenRecenter.centered_mass,hmass]
      exact_mod_cast (show 2*OddMoments.weight c≤20 by omega)
    exact EvenSelectedAxis.selected_anti_excluded 2 6 B (by decide) (by decide)
      (by decide) hw hz' h0 ha (by decide) hB T hT hmT
      (hred 5 (by decide) hrp) (hred 13 (by decide) hrq)
  · let B := EvenRecenter.centered m c g 42 t hn ht
    have hw := EvenCosetTransport.reduced_root m g 85 hn (by decide)
    obtain ⟨S,hS,_,hs,hm'⟩ := selected_coset_transport c g 85 t hn ht C hsub hm
      (fun j hj => hall j (hsub hj))
    have hrp := selected_reduced g 85 t 5 hn ht C S hS hredp
    have hrq := selected_reduced g 85 t 17 hn ht C S hS hredq
    obtain ⟨T,_,_,h0,ha,hz',hT,hmT,hred⟩ :=
      EvenHalfSelected.actual_half_selected m c g 42 t hn ht hcent hz S hs hm'
    have hmass := full_coset_mass c g 85 t hn ht hall
    rw [EvenCosetTransport.coset_mass] at hmass
    have hB : (∑ i, |B i|)≤20 := by
      rw [← EvenAntiTransport.cast_mass]
      change ((∑ i, (EvenRecenter.centered m c g 42 t hn ht i).natAbs : ℕ):ℤ)≤20
      rw [EvenRecenter.centered_mass,hmass]
      exact_mod_cast (show 2*OddMoments.weight c≤20 by omega)
    exact EvenSelectedAxis.selected_anti_excluded 2 8 B (by decide) (by decide)
      (by decide) hw hz' h0 ha (by decide) hB T hT hmT
      (hred 5 (by decide) hrp) (hred 17 (by decide) hrq)
  · let B := EvenRecenter.centered m c g 38 t hn ht
    have hw := EvenCosetTransport.reduced_root m g 77 hn (by decide)
    obtain ⟨S,hS,_,hs,hm'⟩ := selected_coset_transport c g 77 t hn ht C hsub hm
      (fun j hj => hall j (hsub hj))
    have hrp := selected_reduced g 77 t 7 hn ht C S hS hredp
    have hrq := selected_reduced g 77 t 11 hn ht C S hS hredq
    obtain ⟨T,_,_,h0,ha,hz',hT,hmT,hred⟩ :=
      EvenHalfSelected.actual_half_selected m c g 38 t hn ht hcent hz S hs hm'
    have hmass := full_coset_mass c g 77 t hn ht hall
    rw [EvenCosetTransport.coset_mass] at hmass
    have hB : (∑ i, |B i|)≤20 := by
      rw [← EvenAntiTransport.cast_mass]
      change ((∑ i, (EvenRecenter.centered m c g 38 t hn ht i).natAbs : ℕ):ℤ)≤20
      rw [EvenRecenter.centered_mass,hmass]
      exact_mod_cast (show 2*OddMoments.weight c≤20 by omega)
    exact EvenSelectedAxis.selected_anti_excluded 3 5 B (by decide) (by decide)
      (by decide) hw hz' h0 ha (by decide) hB T hT hmT
      (hred 7 (by decide) hrp) (hred 11 (by decide) hrq)
  · let B := EvenRecenter.centered m c g 45 t hn ht
    have hw := EvenCosetTransport.reduced_root m g 91 hn (by decide)
    obtain ⟨S,hS,_,hs,hm'⟩ := selected_coset_transport c g 91 t hn ht C hsub hm
      (fun j hj => hall j (hsub hj))
    have hrp := selected_reduced g 91 t 7 hn ht C S hS hredp
    have hrq := selected_reduced g 91 t 13 hn ht C S hS hredq
    obtain ⟨T,_,_,h0,ha,hz',hT,hmT,hred⟩ :=
      EvenHalfSelected.actual_half_selected m c g 45 t hn ht hcent hz S hs hm'
    have hmass := full_coset_mass c g 91 t hn ht hall
    rw [EvenCosetTransport.coset_mass] at hmass
    have hB : (∑ i, |B i|)≤20 := by
      rw [← EvenAntiTransport.cast_mass]
      change ((∑ i, (EvenRecenter.centered m c g 45 t hn ht i).natAbs : ℕ):ℤ)≤20
      rw [EvenRecenter.centered_mass,hmass]
      exact_mod_cast (show 2*OddMoments.weight c≤20 by omega)
    exact EvenSelectedAxis.selected_anti_excluded 3 6 B (by decide) (by decide)
      (by decide) hw hz' h0 ha (by decide) hB T hT hmT
      (hred 7 (by decide) hrp) (hred 13 (by decide) hrq)

/-- Once a large block is known to be central, the half-turn case is
impossible. This theorem applies to the original selected block and
does not assume that the whole support is minimal. -/
theorem actual_large_origin (c : Fin m → ℤ) (g r s t : ℕ)
    (hn : modulus m=g*((2*r+1)*(2*s+1))) (ht : t<g)
    (hcentral : t=0 ∨ 2*t=g)
    (hshape : (r=2 ∧ s=5) ∨ (r=2 ∧ s=6) ∨ (r=2 ∧ s=8) ∨
      (r=3 ∧ s=5) ∨ (r=3 ∧ s=6))
    (hb : OddMoments.weight c≤10) (hall : allIn c g t)
    (hz : (∑ j : Fin (modulus m), if j.val%g=t then (lift m c j:ℂ)*root m^j.val else 0)=0)
    (C : Finset (Fin (modulus m))) (hsub : C⊆support m c)
    (hm : MinimalZero (term m c) C)
    (hredp : ∃ i∈C, ∃ j∈C, i.val%(g*(2*r+1))≠j.val%(g*(2*r+1)))
    (hredq : ∃ i∈C, ∃ j∈C, i.val%(g*(2*s+1))≠j.val%(g*(2*s+1))) : t=0 := by
  rcases hcentral with h|h
  · exact h
  · exact (half_large_excluded c g r s t hn ht h hshape hb hall hz C hsub hm hredp hredq).elim

end PathUAM.EvenLargeMixedCount
#print axioms PathUAM.EvenLargeMixedCount.half_large_excluded
#print axioms PathUAM.EvenLargeMixedCount.actual_large_origin
