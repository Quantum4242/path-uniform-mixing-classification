import PathUAM.PathEvenActualFamilies

/-! Physical coefficient cap and seven signatures for the global budget.
The zero-bin statistic is never used on the ambient support. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenGlobalCover
open EvenParity EvenProjective EvenCentral35 EvenLargeMixedCount EvenPrimePairMass
variable {m : ℕ}

theorem cap_from_stat (c : Fin m → ℤ) (v : Fin 17 → ℤ)
    (hs : ∀ f : ℕ → ℕ, f 0=0 →
      (∑ i,f (c i).natAbs)=∑ i,f (v i).natAbs)
    (hv : ∀ i,(v i).natAbs≤2) :
    ∀ i,(c i).natAbs≤2 := by
  classical
  let f : ℕ → ℕ := fun k => if 2<k then 1 else 0
  have H := hs f (by decide)
  have h0 : (∑ i : Fin 17,f (v i).natAbs)=0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp [f,not_lt.mpr (hv i)]
  rw [h0] at H
  intro i
  by_contra! hi
  have h := Finset.single_le_sum (f:=fun j : Fin m => f (c j).natAbs)
    (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [H] at h
  simp [f,hi] at h

theorem sym_family_cap (c : Fin m → ℤ) (h : SymFamily c) :
    ∀ i,(c i).natAbs≤2 := by
  obtain ⟨g,hn,hg,hD⟩ := h
  let B := EvenCosetTransport.coeff m c g 35 0 hn hg
  obtain ⟨hs,hz,hcat⟩ := hD
  have hw := EvenCosetTransport.reduced_root m g 35 hn (by decide)
  have h0 := EvenCosetTransport.central_zero_fixed m c g 35 hn hg 0 rfl
  have ha := EvenLargeMixedCount.zero_coset_sym c g 35 hn hg (by decide)
  apply cap_from_stat c (symVec (axes B)) _ (sym_coeff_bound _ hcat)
  intro f hf
  have H := coset_stat c g 35 0 hn hg hs f hf
  have H' := sym_stat B hw hz h0 ha f hf
  change (∑ i : Fin 35,f (B i).natAbs)=2*(∑ i : Fin m,f (c i).natAbs) at H
  have he := H.symm.trans H'
  omega

theorem anti_family_cap (c : Fin m → ℤ) (h : AntiFamily c) :
    ∀ i,(c i).natAbs≤2 := by
  obtain ⟨g,t,hn,ht,hc,hD⟩ := h
  let B := EvenRecenter.centered m c g 17 t hn ht
  obtain ⟨hs,hz,hcat⟩ := hD
  have hw := EvenCosetTransport.reduced_root m g 35 hn (by decide)
  have h0 := EvenRecenter.centered_zero m c g 17 t hn ht hc
  have ha := EvenRecenter.centered_anti m c g 17 t hn ht hc
  apply cap_from_stat c (antiVec (axes B)) _ (anti_catalog_shape _ hcat).2
  intro f hf
  have H := centered_stat c g t hn ht hs f hf
  have H' := anti_stat B hw hz h0 ha f hf
  change (∑ i : Fin 35,f (B i).natAbs)=2*(∑ i : Fin m,f (c i).natAbs) at H
  have he := H.symm.trans H'
  omega

/-- If mass equals occupancy, every nonzero coefficient is a unit. -/
theorem units_of_signature (c : Fin m → ℤ)
    (h : OddMoments.weight c=EvenPrimePairMass.occupied c) :
    ∀ i,(c i).natAbs≤1 := by
  classical
  have H : (∑ i : Fin m,((c i).natAbs-(if (c i).natAbs=0 then 0 else 1)))=0 := by
    rw [Finset.sum_tsub_distrib]
    · change OddMoments.weight c-EvenPrimePairMass.occupied c=0
      omega
    · intro i _
      split <;> omega
  intro i
  have hi := Finset.single_le_sum
    (f:=fun i : Fin m => (c i).natAbs-(if (c i).natAbs=0 then 0 else 1))
    (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [H] at hi
  split at hi <;> omega

/-- Extract the numbers of unit and double coefficients from mass and
occupancy; the cap is an actual physical coefficient cap. -/
theorem abs_counts (c : Fin m → ℤ) (h : ∀ i,(c i).natAbs≤2) :
    OddMoments.weight c=
        (∑ i : Fin m,if (c i).natAbs=1 then 1 else 0)+
        2*(∑ i : Fin m,if (c i).natAbs=2 then 1 else 0) ∧
    EvenPrimePairMass.occupied c=
        (∑ i : Fin m,if (c i).natAbs=1 then 1 else 0)+
        (∑ i : Fin m,if (c i).natAbs=2 then 1 else 0) := by
  constructor
  · unfold OddMoments.weight
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have he : (c i).natAbs=0 ∨ (c i).natAbs=1 ∨ (c i).natAbs=2 := by have := h i; omega
    rcases he with he|he|he <;> simp [he]
  · unfold EvenPrimePairMass.occupied
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have he : (c i).natAbs=0 ∨ (c i).natAbs=1 ∨ (c i).natAbs=2 := by have := h i; omega
    rcases he with he|he|he <;> simp [he]

end PathUAM.EvenGlobalCover
#print axioms PathUAM.EvenGlobalCover.cap_from_stat
#print axioms PathUAM.EvenGlobalCover.sym_family_cap
#print axioms PathUAM.EvenGlobalCover.anti_family_cap
#print axioms PathUAM.EvenGlobalCover.units_of_signature
#print axioms PathUAM.EvenGlobalCover.abs_counts
