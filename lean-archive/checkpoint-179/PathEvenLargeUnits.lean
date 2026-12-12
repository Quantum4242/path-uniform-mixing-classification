import PathUAM.PathEvenActualLargeCount

/-! DP III §4.3. Absolute coefficient pattern of the actual
large mixed mask family: every nonzero physical coefficient is a unit. -/
noncomputable section
namespace PathUAM.EvenLargeMixedCount
open EvenParity EvenProjective CosetArrayTransport
variable {m : ℕ}
local instance (n : ℕ) : NeZero (2*n+1) := ⟨by omega⟩
local instance (r s : ℕ) : NeZero ((2*r+1)*(2*s+1)) :=
  ⟨Nat.mul_ne_zero (by omega) (by omega)⟩

theorem axisMask_unit (n : ℕ) (L : Finset (Fin n)) (j : Fin (2*n+1)) :
    axisMask n L j=0 ∨ axisMask n L j=1 := by
  unfold axisMask
  split <;> simp

theorem maskArray_unit (r s : ℕ) (L : Finset (Fin r) × Finset (Fin s))
    (i : Fin ((2*r+1)*(2*s+1))) : (maskArray r s L i).natAbs≤1 := by
  unfold maskArray
  split
  · dsimp
    rcases axisMask_unit r L.1 _ with h|h <;>
      rcases axisMask_unit s L.2 _ with h'|h' <;> rw [h,h'] <;> decide
  · decide

theorem physical_units (c : Fin m → ℤ) (g r s t : ℕ)
    (hn : modulus m=g*((2*r+1)*(2*s+1))) (ht : t<g)
    (hall : allIn c g t)
    (L : Finset (Fin r) × Finset (Fin s))
    (hrec : EvenCosetTransport.coeff m c g ((2*r+1)*(2*s+1)) t hn ht=maskArray r s L ∨
      EvenCosetTransport.coeff m c g ((2*r+1)*(2*s+1)) t hn ht= -maskArray r s L) :
    ∀ i, (c i).natAbs≤1 := by
  intro i
  by_cases h : c i=0
  · simp [h]
  · let j := idx m (i,false)
    have hj : j∈support m c := (mem_support m c j).mpr (by simpa [j,lift_idx] using h)
    obtain ⟨l,hl⟩ := embed_surjective_on _ _ _ _ hn ht j (hall j hj)
    have H := EvenCosetTransport.coeff_abs m c g _ t hn ht l
    rw [hl] at H
    have hval : lift m c j=c i := by simp [j,lift_idx]
    rw [hval] at H
    rw [← H]
    rcases hrec with he|he
    · rw [he]; exact maskArray_unit r s L l
    · rw [he,Pi.neg_apply,Int.natAbs_neg]; exact maskArray_unit r s L l

theorem actual_large_units (c : Fin m → ℤ) (r s : ℕ)
    (hshape : (r=2 ∧ s=5) ∨ (r=2 ∧ s=6) ∨ (r=2 ∧ s=8) ∨
      (r=3 ∧ s=5) ∨ (r=3 ∧ s=6))
    (h3 : ¬ 3∣modulus m) (hb : OddMoments.weight c≤10)
    (hz : Phase.freq (energy m) c=0) (h : LargeBlock c r s) :
    ∀ i, (c i).natAbs≤1 := by
  obtain ⟨g,hn,hg,hall,L,_,_,hrec⟩ := actual_large_classify c r s hshape h3 hb hz h
  exact physical_units c g r s 0 hn hg hall L hrec

end PathUAM.EvenLargeMixedCount
#print axioms PathUAM.EvenLargeMixedCount.axisMask_unit
#print axioms PathUAM.EvenLargeMixedCount.maskArray_unit
#print axioms PathUAM.EvenLargeMixedCount.physical_units
#print axioms PathUAM.EvenLargeMixedCount.actual_large_units
