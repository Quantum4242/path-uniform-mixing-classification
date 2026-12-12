import PathUAM.PathEvenSelectedAxis

/-! DP III §§4.3–4.5: transport a genuinely selected minimal
vanishing block through the midpoint permutation. This is independent
of the symmetric-mask and large certificate proof chains. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenHalfSelected
open EvenParity EvenProjective EvenCosetTransport EvenRecenter
open Localization Conductor385Closure

theorem shift_mod (h p : ℕ) (hp : p∣2*h+1) (i : Fin (2*h+1)) :
    (shift h i).val%p=(h+i.val)%p := by
  change (if i.val≤h then h+i.val else i.val-(h+1))%p=(h+i.val)%p
  split
  · rfl
  · rename_i hi
    have he : h+i.val=(i.val-(h+1))+(2*h+1) := by omega
    rw [he,Nat.add_mod,Nat.mod_eq_zero_of_dvd hp,add_zero]
    simp

theorem selected_shift (h : ℕ) (B : Fin (2*h+1) → ℤ)
    {w : ℂ} (hw : IsPrimitiveRoot w (2*h+1)) (hw0 : w≠0)
    (S : Finset (Fin (2*h+1))) (hs : ∀ i∈S, B i≠0)
    (hm : MinimalZero (fun i => (B i:ℂ)*w^i.val) S) :
    ∃ T : Finset (Fin (2*h+1)),
      T.image (shift h)=S ∧ T.card=S.card ∧
      (∀ i∈T, B (shift h i)≠0) ∧
      MinimalZero (fun i => (B (shift h i):ℂ)*w^i.val) T ∧
      (∀ p : ℕ, p∣2*h+1 →
        (∃ i∈S, ∃ j∈S, i.val%p≠j.val%p) →
        ∃ i∈T, ∃ j∈T, i.val%p≠j.val%p) := by
  classical
  let T := Finset.univ.filter (fun i : Fin (2*h+1) => shift h i∈S)
  have he : T.image (shift h)=S := by
    ext j
    constructor
    · intro hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      exact (Finset.mem_filter.mp hi).2
    · intro hj
      obtain ⟨i,hi⟩ := (shift_bijective h).2 j
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,by rw [hi]; exact hj⟩,hi⟩
  have hcard : T.card=S.card := by
    rw [← he,Finset.card_image_of_injOn (fun _ _ _ _ hh => shift_injective h hh)]
  let f := fun i : Fin (2*h+1) => (B (shift h i):ℂ)*w^i.val
  have hsum (U : Finset (Fin (2*h+1))) :
      (∑ j∈U.image (shift h),(B j:ℂ)*w^j.val)=w^h*(∑ i∈U,f i) := by
    rw [Finset.sum_image (fun _ _ _ _ hh => shift_injective h hh),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [shift_power h hw i]
    dsimp [f]
    ring
  refine ⟨T,he,hcard,?_,?_,?_⟩
  · intro i hi
    exact hs _ (Finset.mem_filter.mp hi).2
  · refine ⟨?_,?_,?_⟩
    · apply Finset.card_pos.mp
      rw [hcard]
      exact Finset.card_pos.mpr hm.1
    · have H := hsum T
      rw [he,hm.2.1] at H
      exact (mul_eq_zero.mp H.symm).resolve_left (pow_ne_zero _ hw0)
    · intro U hU hne hz
      have hsub : U.image (shift h)⊆S := by
        rw [← he]
        exact Finset.image_subset_image (Finset.ssubset_iff_subset_ne.mp hU).1
      have hlt : (U.image (shift h)).card<S.card := by
        rw [Finset.card_image_of_injOn (fun _ _ _ _ hh => shift_injective h hh),← hcard]
        exact Finset.card_lt_card hU
      have hproper : U.image (shift h)⊂S := Finset.ssubset_iff_subset_ne.mpr
        ⟨hsub,by intro hh; rw [hh] at hlt; omega⟩
      have H := hsum U
      rw [hz,mul_zero] at H
      exact hm.2.2 _ hproper (hne.image (shift h)) H
  · intro p hp hred
    obtain ⟨i,hi,j,hj,hne⟩ := hred
    rw [← he] at hi hj
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hj
    refine ⟨u,hu,v,hv,?_⟩
    intro hh
    apply hne
    rw [shift_mod h p hp u,shift_mod h p hp v]
    simp only [Nat.add_mod h u.val p,Nat.add_mod h v.val p,hh]

/-- Recenter the actual half-turn coset together with the chosen
minimal block, preserving reduction at every prime divisor. -/
theorem actual_half_selected (m : ℕ) (c : Fin m → ℤ) (g h r : ℕ)
    (hn : modulus m=g*(2*h+1)) (hr : r<g) (hc : 2*r=g)
    (hz : (∑ j : Fin (modulus m), if j.val%g=r then (lift m c j:ℂ)*root m^j.val else 0)=0)
    (S : Finset (Fin (2*h+1)))
    (hs : ∀ i∈S, coeff m c g (2*h+1) r hn hr i≠0)
    (hm : MinimalZero (fun i => (coeff m c g (2*h+1) r hn hr i:ℂ)*
      (-(root m)^g)^i.val) S) :
    ∃ T : Finset (Fin (2*h+1)),
      T.image (shift h)=S ∧ T.card=S.card ∧
      centered m c g h r hn hr 0=0 ∧
      (∀ i, centered m c g h r hn hr (reflect (2*h+1) i)=
        -centered m c g h r hn hr i) ∧
      (∑ i, (centered m c g h r hn hr i:ℂ)* (-(root m)^g)^i.val)=0 ∧
      (∀ i∈T,centered m c g h r hn hr i≠0) ∧
      MinimalZero (fun i => (centered m c g h r hn hr i:ℂ)*
        (-(root m)^g)^i.val) T ∧
      (∀ p : ℕ, p∣2*h+1 →
        (∃ i∈S, ∃ j∈S, i.val%p≠j.val%p) →
        ∃ i∈T, ∃ j∈T, i.val%p≠j.val%p) := by
  have hw := reduced_root m g (2*h+1) hn (by omega)
  have hw0 : -(root m)^g≠0 := neg_ne_zero.mpr (pow_ne_zero _ (Complex.exp_ne_zero _))
  obtain ⟨T,he,hcard,hnz,hmin,hred⟩ :=
    selected_shift h (coeff m c g (2*h+1) r hn hr) hw hw0 S hs hm
  exact ⟨T,he,hcard,centered_zero m c g h r hn hr hc,
    centered_anti m c g h r hn hr hc,centered_eval_zero m c g h r hn hr hz,
    hnz,hmin,hred⟩

end PathUAM.EvenHalfSelected
#print axioms PathUAM.EvenHalfSelected.shift_mod
#print axioms PathUAM.EvenHalfSelected.selected_shift
#print axioms PathUAM.EvenHalfSelected.actual_half_selected
