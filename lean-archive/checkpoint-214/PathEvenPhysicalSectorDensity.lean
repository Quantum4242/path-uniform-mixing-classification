import PathUAM.PathEvenActualSectorDensity

/-! DP III §§2,5. Checkpoint 214, candidate source only.
The parity selector s identifies the actual positive-mode indices:
s=true means odd r. The density bias b instead indicates whether r has
the parity of the zero mode h=m+1. They must be independent until the
physical parity of h is imposed. CP213 remains the active verification
baseline. No module or declaration below is claimed to be kernel audited.
-/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenGlobalCover
open EvenParity EvenProjective EvenCentral35 EvenPrimePairMass EvenGlobalBudget

/-- The density bias is one precisely in the parity sector containing the
zero mode (whose original spectral index is m+1). -/
def sectorBias (m : ℕ) (s : Bool) : Bool :=
  if (m+1)%2=1 then s else !s

theorem sectorBias_complement (m : ℕ) (s : Bool) :
    sectorBias m (!s)=!(sectorBias m s) := by
  cases s <;> by_cases h : (m+1)%2=1 <;> simp [sectorBias,h]

/-- The two physical dimension bounds in DP III §2, in natural arithmetic
before casting the normalizer bound to the real numbers. -/
theorem physical_sector_size_bound (m : ℕ) (s : Bool) :
    if sectorBias m s then 4*sectorSize m s≤2*m
    else 4*sectorSize m s≤2*m+2 := by
  cases s <;> by_cases h : (m+1)%2=1 <;>
    simp [sectorBias,sectorSize,h] <;> omega

theorem physical_sector_minN (m : ℕ) (s : Bool) :
    EvenBudget.minN (sectorBias m s) (sectorSize m s)≤2*(m:ℝ)+1 := by
  have h := physical_sector_size_bound m s
  cases hb : sectorBias m s
  · simp only [hb, Bool.false_eq_true, if_false] at h
    have hr : 4*(sectorSize m s:ℝ)≤2*(m:ℝ)+2 := by exact_mod_cast h
    norm_num [EvenBudget.minN,hb] <;> linarith
  · simp only [hb, if_true] at h
    have hr : 4*(sectorSize m s:ℝ)≤2*(m:ℝ) := by exact_mod_cast h
    norm_num [EvenBudget.minN,hb] <;> linarith

/-- The inventory depends on the index parity s, while the correction
polynomial and its moments depend on the independently supplied bias b. -/
theorem actual_sector_corrected_bias (m : ℕ) (s b : Bool) (N : ℝ)
    (hm : 70≤m) (h3 : ¬3∣modulus m)
    (hN : EvenBudget.minN b (sectorSize m s)≤N) (hp : 0<N) :
    let a := fun i => energy m (sectorEmbedding m s i)
    EvenFourier.expectation a (corrected a b N)=1 ∧
    (∀ x : EvenCorrection.Mark (sectorSize m s),
      EvenFourier.expectation a (corrected a b N*EvenFourier.mode a (EvenMarks.code x))=
        EvenCorrection.target b (sectorSize m s) N x) ∧
    ∀ z : EvenFourier.H a,0<corrected a b N z := by
  classical
  let e := sectorEmbedding m s
  let a := fun i => energy m (e i)
  let R := (relations a).erase 0
  have hn := sectorSize_large m s hm
  have hR : ∀ c∈R,OddMoments.weight c≤10 ∧ Phase.freq a c=0 ∧ c≠0 := by
    intro c hc
    obtain ⟨hne,hr⟩ := Finset.mem_erase.mp hc
    obtain ⟨hw,hz⟩ := (mem_relations a c).mp hr
    exact ⟨hw,hz,hne⟩
  obtain ⟨J,hJ,hcard⟩ := sector_inventory e (if s then 1 else 0)
    (sectorEmbedding_parity m s) (sectorEmbedding_complete m s) h3 hn R hR
  obtain ⟨hz,ho⟩ := group_orthogonality a (sector_no_short_four e h3)
  exact corrected_of_inventory a b N (by exact_mod_cast hn) hN hp hz ho J
    (fun c hc => signature_to_pattern c (J c) (hJ c hc).1 (hJ c hc).2) hcard

/-- Actual positive density in either physical parity group, for q=2(m+1),
N=q-1=2m+1 and q≥142. No independent bias or normalizer assumption. -/
theorem physical_sector_corrected (m : ℕ) (s : Bool)
    (hm : 70≤m) (h3 : ¬3∣modulus m) :
    let a := fun i => energy m (sectorEmbedding m s i)
    let b := sectorBias m s
    let N : ℝ := 2*(m:ℝ)+1
    EvenFourier.expectation a (corrected a b N)=1 ∧
    (∀ x : EvenCorrection.Mark (sectorSize m s),
      EvenFourier.expectation a (corrected a b N*EvenFourier.mode a (EvenMarks.code x))=
        EvenCorrection.target b (sectorSize m s) N x) ∧
    ∀ z : EvenFourier.H a,0<corrected a b N z := by
  exact actual_sector_corrected_bias m s (sectorBias m s) (2*(m:ℝ)+1)
    hm h3 (physical_sector_minN m s) (by positivity)

end PathUAM.EvenGlobalCover
#print axioms PathUAM.EvenGlobalCover.sectorBias_complement
#print axioms PathUAM.EvenGlobalCover.physical_sector_size_bound
#print axioms PathUAM.EvenGlobalCover.physical_sector_minN
#print axioms PathUAM.EvenGlobalCover.actual_sector_corrected_bias
#print axioms PathUAM.EvenGlobalCover.physical_sector_corrected
