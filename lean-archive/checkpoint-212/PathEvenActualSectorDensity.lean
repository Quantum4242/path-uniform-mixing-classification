import PathUAM.PathEvenCanonicalSector
import PathUAM.PathEvenGlobalBudget

/-! DP III §5. Discharge the actual inventory hypotheses of the corrected
density theorem for both canonical parity groups. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenGlobalCover
open EvenParity EvenProjective EvenCentral35 EvenPrimePairMass EvenGlobalBudget
variable {n : ℕ}

theorem signature_to_pattern (c : Fin n → ℤ) (p : Fin 7)
    (hs : physicalSignature c=sig p) (hc : ∀ i,(c i).natAbs≤cap p) :
    EvenGlobalBudget.Pattern c p := by
  have hcap : cap p=EvenEnvelopeBridge.patternBound p := by fin_cases p <;> decide
  have htwo : cap p≤2 := by fin_cases p <;> decide
  obtain ⟨hw,ho⟩ := abs_counts c (fun i => (hc i).trans htwo)
  have hW := congrArg Prod.fst hs
  have hO := congrArg Prod.snd hs
  change OddMoments.weight c=(sig p).1 at hW
  change EvenPrimePairMass.occupied c=(sig p).2 at hO
  have hcount (k : ℕ) : EvenGlobalBudget.count c k=
      ((∑ i : Fin n,if (c i).natAbs=k then (1:ℕ) else 0):ℕ) := by
    unfold EvenGlobalBudget.count
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp
  refine ⟨fun i => by simpa only [← hcap] using hc i,?_,?_⟩
  all_goals
    fin_cases p <;>
      norm_num [sig,EvenGlobalBudget.ones,EvenGlobalBudget.twos,Matrix.cons_val_zero,Matrix.cons_val_succ] at hW hO ⊢ <;>
      rw [hcount] <;> omega

theorem actual_sector_corrected (m : ℕ) (b : Bool) (N : ℝ)
    (hm : 70≤m) (h3 : ¬3∣modulus m)
    (hN : EvenBudget.minN b (sectorSize m b)≤N) (hp : 0<N) :
    let a := fun i => energy m (sectorEmbedding m b i)
    EvenFourier.expectation a (corrected a b N)=1 ∧
    (∀ x : EvenCorrection.Mark (sectorSize m b),
      EvenFourier.expectation a (corrected a b N*EvenFourier.mode a (EvenMarks.code x))=
        EvenCorrection.target b (sectorSize m b) N x) ∧
    ∀ z : EvenFourier.H a,0<corrected a b N z := by
  classical
  let e := sectorEmbedding m b
  let a := fun i => energy m (e i)
  let R := (relations a).erase 0
  have hn := sectorSize_large m b hm
  have hR : ∀ c∈R,OddMoments.weight c≤10 ∧ Phase.freq a c=0 ∧ c≠0 := by
    intro c hc
    obtain ⟨hne,hr⟩ := Finset.mem_erase.mp hc
    obtain ⟨hw,hz⟩ := (mem_relations a c).mp hr
    exact ⟨hw,hz,hne⟩
  obtain ⟨J,hJ,hcard⟩ := sector_inventory e (if b then 1 else 0)
    (sectorEmbedding_parity m b) (sectorEmbedding_complete m b) h3 hn R hR
  obtain ⟨hz,ho⟩ := group_orthogonality a (sector_no_short_four e h3)
  exact corrected_of_inventory a b N (by exact_mod_cast hn) hN hp hz ho J
    (fun c hc => signature_to_pattern c (J c) (hJ c hc).1 (hJ c hc).2) hcard

end PathUAM.EvenGlobalCover
#print axioms PathUAM.EvenGlobalCover.signature_to_pattern
#print axioms PathUAM.EvenGlobalCover.actual_sector_corrected
