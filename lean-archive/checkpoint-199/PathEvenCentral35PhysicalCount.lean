import PathUAM.PathEvenCentral35Stat

/-! DP III §4.4. Physical central vectors inherit catalogue signatures
and multiplicities. All hypotheses identify actual supported vectors. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenCentral35
open EvenParity EvenProjective EvenLargeMixedCount EvenBlockLocalization EvenMixedLocalization
open Localization Conductor385Closure
variable {m : ℕ}

def physicalSignature (c : Fin m → ℤ) : ℕ × ℕ :=
  (OddMoments.weight c,EvenPrimePairMass.occupied c)

theorem occupied_eq (v : Fin 17 → ℤ) :
    occupied v=EvenPrimePairMass.occupied v := by
  classical
  unfold occupied EvenPrimePairMass.occupied
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : v i=0
  · simp [h]
  · have hn : (v i).natAbs≠0 := by omega
    simp [h,hn]

def SymData (c : Fin m → ℤ) (g : ℕ) (hn : modulus m=g*35) (hg : 0<g) : Prop :=
  let B := EvenCosetTransport.coeff m c g 35 0 hn hg
  allIn c g 0 ∧ (∑ i,(B i:ℂ)* (-(root m)^g)^i.val)=0 ∧ axes B∈symCatalog

def AntiData (c : Fin m → ℤ) (g t : ℕ) (hn : modulus m=g*35) (ht : t<g) : Prop :=
  let B := EvenRecenter.centered m c g 17 t hn ht
  allIn c g t ∧ (∑ i,(B i:ℂ)* (-(root m)^g)^i.val)=0 ∧ axes B∈antiCatalog

theorem sym_physical_signature (c : Fin m → ℤ) (g : ℕ)
    (hn : modulus m=g*35) (hg : 0<g) (h : SymData c g hn hg) :
    physicalSignature c=signature (symVec (axes (EvenCosetTransport.coeff m c g 35 0 hn hg))) := by
  let B := EvenCosetTransport.coeff m c g 35 0 hn hg
  obtain ⟨hs,hz,hcat⟩ := h
  have hw := EvenCosetTransport.reduced_root m g 35 hn (by decide)
  have h0 : B 0=0 := EvenCosetTransport.central_zero_fixed m c g 35 hn hg 0 rfl
  have ha : ∀ i,B (reflect 35 i)=B i := EvenLargeMixedCount.zero_coset_sym c g 35 hn hg (by decide)
  have stat (f : ℕ → ℕ) (hf : f 0=0) :
      (∑ i,f (c i).natAbs)=∑ i,f (symVec (axes B) i).natAbs := by
    have H := coset_stat c g 35 0 hn hg hs f hf
    have H' := sym_stat B hw hz h0 ha f hf
    change (∑ i,f (B i).natAbs)=_ at H
    omega
  apply Prod.ext
  · exact stat id rfl
  · change EvenPrimePairMass.occupied c=occupied (symVec (axes B))
    rw [occupied_eq]
    exact stat (fun k => if k=0 then 0 else 1) rfl

theorem anti_physical_signature (c : Fin m → ℤ) (g t : ℕ)
    (hn : modulus m=g*35) (ht : t<g) (hc : 2*t=g) (h : AntiData c g t hn ht) :
    physicalSignature c=(10,9) := by
  let B := EvenRecenter.centered m c g 17 t hn ht
  obtain ⟨hs,hz,hcat⟩ := h
  have hw := EvenCosetTransport.reduced_root m g 35 hn (by decide)
  have h0 := EvenRecenter.centered_zero m c g 17 t hn ht hc
  have ha := EvenRecenter.centered_anti m c g 17 t hn ht hc
  have stat (f : ℕ → ℕ) (hf : f 0=0) :
      (∑ i,f (c i).natAbs)=∑ i,f (antiVec (axes B) i).natAbs := by
    have H := centered_stat c g t hn ht hs f hf
    have H' := anti_stat B hw hz h0 ha f hf
    change (∑ i,f (B i).natAbs)=_ at H
    omega
  have H : physicalSignature c=signature (antiVec (axes B)) := by
    apply Prod.ext
    · exact stat id rfl
    · change EvenPrimePairMass.occupied c=occupied (antiVec (axes B))
      rw [occupied_eq]
      exact stat (fun k => if k=0 then 0 else 1) rfl
  exact H.trans (anti_catalog_shape _ hcat).1

theorem sym_physical_count (R : Finset (Fin m → ℤ)) (g w k : ℕ)
    (hn : modulus m=g*35) (hg : 0<g)
    (hR : ∀ c∈R, SymData c g hn hg ∧ physicalSignature c=(w,k)) :
    R.card≤(symClass w k).card := by
  classical
  let F := fun c : Fin m → ℤ => axes (EvenCosetTransport.coeff m c g 35 0 hn hg)
  have hw := EvenCosetTransport.reduced_root m g 35 hn (by decide)
  have hi : (R.image F).card=R.card := by
    apply Finset.card_image_of_injOn
    intro c hc d hd he
    obtain ⟨hs,hz,hcat⟩ := (hR c hc).1
    obtain ⟨hs',hz',hcat'⟩ := (hR d hd).1
    apply coeff_injective_supported c d g 35 0 hn hg hs hs'
    exact sym_axes_injective _ _ hw hz hz'
      (EvenCosetTransport.central_zero_fixed m c g 35 hn hg 0 rfl)
      (EvenCosetTransport.central_zero_fixed m d g 35 hn hg 0 rfl)
      (EvenLargeMixedCount.zero_coset_sym c g 35 hn hg (by decide))
      (EvenLargeMixedCount.zero_coset_sym d g 35 hn hg (by decide)) he
  have hs : R.image F⊆symClass w k := by
    intro x hx
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨(hR c hc).1.2.2,
      (sym_physical_signature c g hn hg (hR c hc).1).symm.trans (hR c hc).2⟩
  have H := Finset.card_le_card hs
  rwa [hi] at H

theorem anti_physical_count (R : Finset (Fin m → ℤ)) (g t : ℕ)
    (hn : modulus m=g*35) (ht : t<g) (hc : 2*t=g)
    (hR : ∀ c∈R, AntiData c g t hn ht) : R.card≤24 := by
  classical
  let F := fun c : Fin m → ℤ => axes (EvenRecenter.centered m c g 17 t hn ht)
  have hw := EvenCosetTransport.reduced_root m g 35 hn (by decide)
  have hi : (R.image F).card=R.card := by
    apply Finset.card_image_of_injOn
    intro c hC d hD he
    obtain ⟨hs,hz,hcat⟩ := hR c hC
    obtain ⟨hs',hz',hcat'⟩ := hR d hD
    have H := anti_axes_injective _ _ hw hz hz'
      (EvenRecenter.centered_zero m c g 17 t hn ht hc)
      (EvenRecenter.centered_zero m d g 17 t hn ht hc)
      (EvenRecenter.centered_anti m c g 17 t hn ht hc)
      (EvenRecenter.centered_anti m d g 17 t hn ht hc) he
    apply coeff_injective_supported c d g 35 t hn ht hs hs'
    funext i
    obtain ⟨j,rfl⟩ := (EvenRecenter.shift_bijective 17).surjective i
    exact congrFun H j
  have hs : R.image F⊆antiCatalog := by
    intro x hx
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hx
    exact (hR c hc).2.2
  have H := Finset.card_le_card hs
  rwa [hi,anti_catalog_card] at H

theorem zero_restriction_data (c : Fin m → ℤ) (g : ℕ)
    (hn : modulus m=g*35) (hg : 0<g)
    (h3 : ¬3∣modulus m) (hb : OddMoments.weight c≤10)
    (hz : Phase.freq (energy m) c=0)
    (C : Finset (Fin (modulus m))) (hC : C⊆support m c)
    (hm : MinimalZero (term m c) C) (hbig : 10≤C.card)
    (hres : ∀ i∈C,i.val%g=0)
    (h5 : ∃ i∈C,∃ j∈C,i.val%(g*5)≠j.val%(g*5))
    (h7 : ∃ i∈C,∃ j∈C,i.val%(g*7)≠j.val%(g*7)) :
    SymData (restrict c g 0) g hn hg := by
  have hsh : Shape 35 C.card := Or.inl (Or.inr (Or.inl ⟨rfl,hbig⟩))
  have hl := localize_mixed m c h3 hb hz C hC hm 35 g 0 hn hsh (by decide) hres 0
  have hzero := (EvenCosetTransport.coset_zero_iff m c g 35 0 hn hg).mp hl
  have hcat := actual_zero_catalog c g hn hg h3 hb hz C hC hm hbig hres h5 h7
  unfold SymData
  rw [restrict_coeff c g 0 hn hg (Or.inl rfl)]
  exact ⟨restrict_allIn c g 0 hn hg (Or.inl rfl),hzero,hcat⟩

theorem half_restriction_data (c : Fin m → ℤ) (g t : ℕ)
    (hn : modulus m=g*35) (ht : t<g) (hc : 2*t=g)
    (h3 : ¬3∣modulus m) (hb : OddMoments.weight c≤10)
    (hz : Phase.freq (energy m) c=0)
    (C : Finset (Fin (modulus m))) (hC : C⊆support m c)
    (hm : MinimalZero (term m c) C) (hbig : 10≤C.card)
    (hres : ∀ i∈C,i.val%g=t)
    (h5 : ∃ i∈C,∃ j∈C,i.val%(g*5)≠j.val%(g*5))
    (h7 : ∃ i∈C,∃ j∈C,i.val%(g*7)≠j.val%(g*7)) :
    AntiData (restrict c g t) g t hn ht := by
  have hsh : Shape 35 C.card := Or.inl (Or.inr (Or.inl ⟨rfl,hbig⟩))
  have hl := localize_mixed m c h3 hb hz C hC hm 35 g t hn hsh (by decide) hres t
  have hzero := EvenRecenter.centered_eval_zero m c g 17 t hn ht hl
  have hcat := actual_half_catalog c g t hn ht hc h3 hb hz C hC hm hbig hres h5 h7
  have H : EvenRecenter.centered m (restrict c g t) g 17 t hn ht=
      EvenRecenter.centered m c g 17 t hn ht := by
    funext i
    unfold EvenRecenter.centered
    rw [restrict_coeff c g t hn ht (Or.inr hc)]
  unfold AntiData
  rw [H]
  exact ⟨restrict_allIn c g t hn ht (Or.inr hc),hzero,hcat⟩

end PathUAM.EvenCentral35
#print axioms PathUAM.EvenCentral35.occupied_eq
#print axioms PathUAM.EvenCentral35.sym_physical_signature
#print axioms PathUAM.EvenCentral35.anti_physical_signature
#print axioms PathUAM.EvenCentral35.sym_physical_count
#print axioms PathUAM.EvenCentral35.anti_physical_count
#print axioms PathUAM.EvenCentral35.zero_restriction_data
#print axioms PathUAM.EvenCentral35.half_restriction_data
