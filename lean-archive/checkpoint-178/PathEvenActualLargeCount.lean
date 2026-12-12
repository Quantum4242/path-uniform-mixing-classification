import PathUAM.PathEvenLargeHalfExclude

/-! DP III §4.3: actual selected large mixed blocks and the six
multiplicity bounds. The geometry hypotheses refer to a genuine
minimal block, not to a separately postulated CRT array. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenLargeMixedCount
open EvenParity EvenProjective EvenBlockLocalization EvenMixedLocalization
open Localization CosetArrayTransport
variable {m : ℕ}

def LargeBlock (c : Fin m → ℤ) (r s : ℕ) : Prop :=
  ∃ (g t : ℕ) (C : Finset (Fin (modulus m))),
    modulus m=g*((2*r+1)*(2*s+1)) ∧ t<g ∧ C⊆support m c ∧
    MinimalZero (term m c) C ∧ Shape ((2*r+1)*(2*s+1)) C.card ∧
    14≤C.card ∧
    (∀ i∈C,i.val%g=t) ∧
    (∃ i∈C, ∃ j∈C, i.val%(g*(2*r+1))≠j.val%(g*(2*r+1))) ∧
    (∃ i∈C, ∃ j∈C, i.val%(g*(2*s+1))≠j.val%(g*(2*s+1)))

theorem actual_large_classify (c : Fin m → ℤ) (r s : ℕ)
    (hshape : (r=2 ∧ s=5) ∨ (r=2 ∧ s=6) ∨ (r=2 ∧ s=8) ∨
      (r=3 ∧ s=5) ∨ (r=3 ∧ s=6))
    (h3 : ¬ 3∣modulus m) (hb : OddMoments.weight c≤10)
    (hz : Phase.freq (energy m) c=0) (h : LargeBlock c r s) :
    ∃ (g : ℕ) (hn : modulus m=g*((2*r+1)*(2*s+1))) (hg : 0 < g),
      allIn c g 0 ∧ ∃ L : Finset (Fin r) × Finset (Fin s),
      CentralMixed.Inventory r s L.1.card L.2.card ∧
      (OddMoments.weight c:ℤ)=CentralMixed.baseline r s L.1.card L.2.card ∧
      (EvenCosetTransport.coeff m c g ((2*r+1)*(2*s+1)) 0 hn hg=maskArray r s L ∨
       EvenCosetTransport.coeff m c g ((2*r+1)*(2*s+1)) 0 hn hg= -maskArray r s L) := by
  obtain ⟨g,t,C,hn,ht,hsub,hm,hsh,hbig,hres,hredp,hredq⟩ := h
  have hp : (2*r+1).Prime := by
    rcases hshape with h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> decide
  have hq : (2*s+1).Prime := by
    rcases hshape with h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> decide
  have hc : (2*r+1).Coprime (2*s+1) := by
    rcases hshape with h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> decide
  have hmix : ¬ ((2*r+1)*(2*s+1)).Prime := by
    rcases hshape with h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> decide
  have hcond : CentralMixed.Conductors r s := by
    rcases hshape with h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> decide
  have hcent := EvenCenterGeometry.large_block_central m c C hsub g _ t hn ht hres hb (by omega)
  have hall : allIn c g t :=
    EvenLargeCenter.large_mixed_all_in_coset m c h3 hb hz C hsub hm _ g t hn ht hsh hmix hres hbig
  have hlocal := localize_mixed m c h3 hb hz C hsub hm _ g t hn hsh hmix hres t
  have ht0 := actual_large_origin c g r s t hn ht hcent hshape hb hall hlocal C hsub hm hredp hredq
  subst t
  exact ⟨g,hn,ht,hall,actual_zero_mask c g r s hn ht hp hq hc hcond hb hz hall C hsub hm hredp hredq⟩

/-- At a fixed conductor, all relations have the same coset spacing.
The normalized array count is therefore also a physical vector count. -/
theorem actual_large_weight_count (R : Finset (Fin m → ℤ)) (r s u v w : ℕ)
    (hshape : (r=2 ∧ s=5) ∨ (r=2 ∧ s=6) ∨ (r=2 ∧ s=8) ∨
      (r=3 ∧ s=5) ∨ (r=3 ∧ s=6))
    (h3 : ¬ 3∣modulus m)
    (hR : ∀ c∈R, OddMoments.weight c≤10 ∧
      Phase.freq (energy m) c=0 ∧ LargeBlock c r s ∧ OddMoments.weight c=w)
    (hunique : ∀ a b : ℕ, CentralMixed.Inventory r s a b →
      CentralMixed.baseline r s a b=w → a=u ∧ b=v) :
    R.card≤2*(r.choose u*s.choose v) := by
  classical
  by_cases hne : R.Nonempty
  · obtain ⟨c,hc⟩ := hne
    obtain ⟨hb,hz,hblk,hw⟩ := hR c hc
    obtain ⟨g,hn,hg,_,_⟩ := actual_large_classify c r s hshape h3 hb hz hblk
    have H (x : Fin m → ℤ) (hx : x∈R) :
        allIn x g 0 ∧ ∃ L : Finset (Fin r) × Finset (Fin s),
          L.1.card=u ∧ L.2.card=v ∧
          (EvenCosetTransport.coeff m x g ((2*r+1)*(2*s+1)) 0 hn hg=maskArray r s L ∨
           EvenCosetTransport.coeff m x g ((2*r+1)*(2*s+1)) 0 hn hg= -maskArray r s L) := by
      obtain ⟨hb',hz',hblk',hw'⟩ := hR x hx
      obtain ⟨g',hn',hg',hAll,L,hI,hW,hrec⟩ :=
        actual_large_classify x r s hshape h3 hb' hz' hblk'
      have he : g'=g := mul_right_cancel₀ (by positivity : (2*r+1)*(2*s+1)≠0) (hn'.symm.trans hn)
      subst g'
      obtain ⟨hu,hv⟩ := hunique L.1.card L.2.card hI (by rw [← hW,hw'])
      exact ⟨hAll,L,hu,hv,hrec⟩
    apply physical_mask_count R g r s u v 0 hn hg (fun x hx => (H x hx).1)
    intro x hx
    obtain ⟨L,hu,hv,hrec⟩ := (H x hx).2
    exact ⟨L.1,L.2,hu,hv,hrec⟩
  · have he : R=∅ := by
      by_contra h
      exact hne (Finset.nonempty_iff_ne_empty.mpr h)
    simp [he]

theorem count_2_5_7 (R : Finset (Fin m → ℤ))
    (h3 : ¬ 3∣modulus m)
    (hR : ∀ c∈R, OddMoments.weight c≤10 ∧
      Phase.freq (energy m) c=0 ∧ LargeBlock c 2 5 ∧ OddMoments.weight c=7) :
    R.card≤2 := by
  have H := actual_large_weight_count R 2 5 2 5 7 (by decide) h3 hR (by
    intro a b hi hw
    rcases hi with hi|hi|hi|hi|hi|hi <;>
      norm_num at hi <;> try (obtain ⟨ha,hb⟩ := hi
      rw [ha,hb] at hw
      norm_num [CentralMixed.baseline] at hw) <;> omega)
  norm_num at H
  exact H

theorem count_2_5_10 (R : Finset (Fin m → ℤ))
    (h3 : ¬ 3∣modulus m)
    (hR : ∀ c∈R, OddMoments.weight c≤10 ∧
      Phase.freq (energy m) c=0 ∧ LargeBlock c 2 5 ∧ OddMoments.weight c=10) :
    R.card≤10 := by
  have H := actual_large_weight_count R 2 5 2 4 10 (by decide) h3 hR (by
    intro a b hi hw
    rcases hi with hi|hi|hi|hi|hi|hi <;>
      norm_num at hi <;> try (obtain ⟨ha,hb⟩ := hi
      rw [ha,hb] at hw
      norm_num [CentralMixed.baseline] at hw) <;> omega)
  norm_num at H
  exact H

theorem count_2_6_8 (R : Finset (Fin m → ℤ))
    (h3 : ¬ 3∣modulus m)
    (hR : ∀ c∈R, OddMoments.weight c≤10 ∧
      Phase.freq (energy m) c=0 ∧ LargeBlock c 2 6 ∧ OddMoments.weight c=8) :
    R.card≤2 := by
  have H := actual_large_weight_count R 2 6 2 6 8 (by decide) h3 hR (by
    intro a b hi hw
    rcases hi with hi|hi|hi|hi|hi|hi <;>
      norm_num at hi <;> try (obtain ⟨ha,hb⟩ := hi
      rw [ha,hb] at hw
      norm_num [CentralMixed.baseline] at hw) <;> omega)
  norm_num at H
  exact H

theorem count_2_8_10 (R : Finset (Fin m → ℤ))
    (h3 : ¬ 3∣modulus m)
    (hR : ∀ c∈R, OddMoments.weight c≤10 ∧
      Phase.freq (energy m) c=0 ∧ LargeBlock c 2 8 ∧ OddMoments.weight c=10) :
    R.card≤2 := by
  have H := actual_large_weight_count R 2 8 2 8 10 (by decide) h3 hR (by
    intro a b hi hw
    rcases hi with hi|hi|hi|hi|hi|hi <;>
      norm_num at hi <;> try (obtain ⟨ha,hb⟩ := hi
      rw [ha,hb] at hw
      norm_num [CentralMixed.baseline] at hw) <;> omega)
  norm_num at H
  exact H

theorem count_3_5_8 (R : Finset (Fin m → ℤ))
    (h3 : ¬ 3∣modulus m)
    (hR : ∀ c∈R, OddMoments.weight c≤10 ∧
      Phase.freq (energy m) c=0 ∧ LargeBlock c 3 5 ∧ OddMoments.weight c=8) :
    R.card≤2 := by
  have H := actual_large_weight_count R 3 5 3 5 8 (by decide) h3 hR (by
    intro a b hi hw
    rcases hi with hi|hi|hi|hi|hi|hi <;>
      norm_num at hi <;> try (obtain ⟨ha,hb⟩ := hi
      rw [ha,hb] at hw
      norm_num [CentralMixed.baseline] at hw) <;> omega)
  norm_num at H
  exact H

theorem count_3_6_9 (R : Finset (Fin m → ℤ))
    (h3 : ¬ 3∣modulus m)
    (hR : ∀ c∈R, OddMoments.weight c≤10 ∧
      Phase.freq (energy m) c=0 ∧ LargeBlock c 3 6 ∧ OddMoments.weight c=9) :
    R.card≤2 := by
  have H := actual_large_weight_count R 3 6 3 6 9 (by decide) h3 hR (by
    intro a b hi hw
    rcases hi with hi|hi|hi|hi|hi|hi <;>
      norm_num at hi <;> try (obtain ⟨ha,hb⟩ := hi
      rw [ha,hb] at hw
      norm_num [CentralMixed.baseline] at hw) <;> omega)
  norm_num at H
  exact H

end PathUAM.EvenLargeMixedCount
#print axioms PathUAM.EvenLargeMixedCount.actual_large_classify
#print axioms PathUAM.EvenLargeMixedCount.actual_large_weight_count
#print axioms PathUAM.EvenLargeMixedCount.count_2_5_7
#print axioms PathUAM.EvenLargeMixedCount.count_2_5_10
#print axioms PathUAM.EvenLargeMixedCount.count_2_6_8
#print axioms PathUAM.EvenLargeMixedCount.count_2_8_10
#print axioms PathUAM.EvenLargeMixedCount.count_3_5_8
#print axioms PathUAM.EvenLargeMixedCount.count_3_6_9
