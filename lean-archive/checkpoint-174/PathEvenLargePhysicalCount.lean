import PathUAM.PathEvenLargeSymMask
import PathUAM.PathEvenPrimeReconstruction

/-! DP III §4.3. Transport between genuine localized physical
relations and signed coset coefficients. In particular, passing to
the CRT array does not increase or decrease the number of relations
whose entire support is in a fixed coset. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenLargeMixedCount
open EvenParity EvenProjective Localization CosetArrayTransport
variable {m : ℕ}

def allIn (c : Fin m → ℤ) (g r : ℕ) : Prop :=
  ∀ j∈support m c, j.val%g=r

theorem coeff_injective_supported (c d : Fin m → ℤ) (g k r : ℕ)
    (hn : modulus m=g*k) (hr : r<g)
    (hc : allIn c g r) (hd : allIn d g r)
    (he : EvenCosetTransport.coeff m c g k r hn hr =
      EvenCosetTransport.coeff m d g k r hn hr) : c=d := by
  funext i
  let j := idx m (i,false)
  have hval (v : Fin m → ℤ) : lift m v j=v i := by simp [j,lift_idx]
  by_cases hj : j.val%g=r
  · obtain ⟨l,hl⟩ := embed_surjective_on (modulus m) g k r hn hr j hj
    have H := congrFun he l
    simp only [EvenCosetTransport.coeff,hl] at H
    have hnz : (-1:ℤ)^l.val≠0 := pow_ne_zero _ (by norm_num)
    have H' : lift m c j=lift m d j := mul_left_cancel₀ hnz H
    simpa only [hval] using H'
  · have hz (v : Fin m → ℤ) (hv : allIn v g r) : v i=0 := by
      by_contra h
      exact hj (hv j ((mem_support m v j).mpr (by simpa only [hval] using h)))
    rw [hz c hc,hz d hd]

theorem coset_image_card (R : Finset (Fin m → ℤ)) (g k r : ℕ)
    (hn : modulus m=g*k) (hr : r<g) (hR : ∀ c∈R, allIn c g r) :
    (R.image (fun c => EvenCosetTransport.coeff m c g k r hn hr)).card=R.card := by
  classical
  apply Finset.card_image_of_injOn
  intro c hc d hd he
  exact coeff_injective_supported c d g k r hn hr (hR c hc) (hR d hd) he

/-- Each term of the original relation has the same nonzero common
phase factor after reduction, even if the selected block is a proper
subset of the entire supported coset. -/
theorem coset_term (c : Fin m → ℤ) (g k r : ℕ)
    (hn : modulus m=g*k) (hr : r<g) (i : Fin k) :
    term m c (embed (modulus m) g k r hn hr i) =
      root m^r*((EvenCosetTransport.coeff m c g k r hn hr i:ℂ)*
        (-(root m)^g)^i.val) := by
  change (lift m c _ :ℂ)*root m^(r+g*i.val)=_
  rw [pow_add,pow_mul]
  unfold EvenCosetTransport.coeff
  push_cast
  rw [show ((-1:ℂ)^i.val)* (lift m c (embed (modulus m) g k r hn hr i):ℂ) * (-(root m)^g)^i.val =
       (lift m c (embed (modulus m) g k r hn hr i):ℂ) * (((-1:ℂ)^i.val)* (-(root m)^g)^i.val) by ring,
      ← mul_pow,show (-1:ℂ)*(-(root m)^g)=(root m)^g by ring]
  ring

theorem selected_coset_transport (c : Fin m → ℤ) (g k r : ℕ)
    (hn : modulus m=g*k) (hr : r<g)
    (C : Finset (Fin (modulus m))) (hC : C⊆support m c)
    (hm : MinimalZero (term m c) C) (hres : ∀ j∈C,j.val%g=r) :
    ∃ S : Finset (Fin k),
      S.image (embed (modulus m) g k r hn hr)=C ∧
      S.card=C.card ∧
      (∀ i∈S,EvenCosetTransport.coeff m c g k r hn hr i≠0) ∧
      MinimalZero (fun i => (EvenCosetTransport.coeff m c g k r hn hr i:ℂ)*
        (-(root m)^g)^i.val) S := by
  classical
  let E := embed (modulus m) g k r hn hr
  let S := Finset.univ.filter (fun i : Fin k => E i∈C)
  have hE : Function.Injective E := embed_injective _ _ _ _ hn hr
  have hSC : S.image E=C := by
    ext j
    constructor
    · intro hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      exact (Finset.mem_filter.mp hi).2
    · intro hj
      obtain ⟨i,hi⟩ := embed_surjective_on _ _ _ _ hn hr j (hres j hj)
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi ▸ hj⟩,hi⟩
  have hcard : S.card=C.card := by
    rw [← hSC,Finset.card_image_of_injOn (fun _ _ _ _ he => hE he)]
  let f := fun i : Fin k => (EvenCosetTransport.coeff m c g k r hn hr i:ℂ)*
    (-(root m)^g)^i.val
  have hsum (T : Finset (Fin k)) :
      (∑ j∈T.image E,term m c j)=root m^r*(∑ i∈T,f i) := by
    rw [Finset.sum_image (fun _ _ _ _ he => hE he),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact coset_term c g k r hn hr i
  have hroot : root m^r≠0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  refine ⟨S,hSC,hcard,?_,?_,?_,?_⟩
  · intro i hi
    have hj := hC ((Finset.mem_filter.mp hi).2)
    have hz := (mem_support m c (E i)).mp hj
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hz
  · apply Finset.card_pos.mp
    rw [hcard]
    exact Finset.card_pos.mpr hm.1
  · have H := hsum S
    rw [hSC,hm.2.1] at H
    exact (mul_eq_zero.mp H.symm).resolve_left hroot
  · intro T hT hne hz
    have hsub : T.image E⊆C := by rw [← hSC]; exact Finset.image_subset_image (Finset.ssubset_iff_subset_ne.mp hT).1
    have hlt : (T.image E).card<C.card := by
      rw [Finset.card_image_of_injOn (fun _ _ _ _ he => hE he),← hcard]
      exact Finset.card_lt_card hT
    have hproper : T.image E⊂C := Finset.ssubset_iff_subset_ne.mpr ⟨hsub,by
      intro he
      rw [he] at hlt
      omega⟩
    have H := hsum T
    rw [hz,mul_zero] at H
    exact hm.2.2 _ hproper (hne.image E) H

/-- Count physical relations directly by the signed masks of their
actual coset coefficients. All hypotheses refer to the same geometry.
The count is independent of the ambient spacing g. -/
theorem physical_mask_count (R : Finset (Fin m → ℤ)) (g r s u v t : ℕ)
    (hn : modulus m=g*((2*r+1)*(2*s+1))) (ht : t<g)
    (hR : ∀ c∈R, allIn c g t)
    (hmask : ∀ c∈R, ∃ a : Finset (Fin r), ∃ b : Finset (Fin s),
      a.card=u ∧ b.card=v ∧
      (EvenCosetTransport.coeff m c g ((2*r+1)*(2*s+1)) t hn ht=maskArray r s (a,b) ∨
       EvenCosetTransport.coeff m c g ((2*r+1)*(2*s+1)) t hn ht= -maskArray r s (a,b))) :
    R.card≤2*(r.choose u*s.choose v) := by
  classical
  let F := fun c => EvenCosetTransport.coeff m c g ((2*r+1)*(2*s+1)) t hn ht
  have hcov : ∀ z∈R.image F, ∃ a : Finset (Fin r), ∃ b : Finset (Fin s),
      a.card=u ∧ b.card=v ∧ (z=maskArray r s (a,b) ∨ z= -maskArray r s (a,b)) := by
    intro z hz
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hz
    exact hmask c hc
  have H := signed_masks_bound r s u v (maskArray r s) (R.image F) hcov
  have hcard := coset_image_card R g ((2*r+1)*(2*s+1)) t hn ht hR
  change (R.image F).card=R.card at hcard
  rwa [hcard] at H

end PathUAM.EvenLargeMixedCount
#print axioms PathUAM.EvenLargeMixedCount.coeff_injective_supported
#print axioms PathUAM.EvenLargeMixedCount.coset_image_card
#print axioms PathUAM.EvenLargeMixedCount.coset_term
#print axioms PathUAM.EvenLargeMixedCount.selected_coset_transport
#print axioms PathUAM.EvenLargeMixedCount.physical_mask_count
