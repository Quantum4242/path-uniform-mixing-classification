import PathUAM.PathEvenFiniteLookup
open PathUAM.EvenFiniteInteger PathUAM.EvenFourier PathUAM.EvenHistogramRead PathUAM.EvenSectorFourier

namespace CP442Prune

/-- Share the degree-pruning lemma previously duplicated in each coefficient module. -/
theorem read_outside_integer {n : ℕ} (b : Bool) (ds : List Bool)
    (v : Fin n → ℤ) (K : ℕ) (hk : ∀ i, (v i).natAbs ≤ K)
    (hw : wordDegree ds < PathUAM.OddMoments.weight v) :
    iScaledRead n b ds K (iCounts v) = 0 := by
  have h := scaledRead_cast n b ds K (iCounts v)
  rw [cast_counts, PathUAM.EvenHistogramRead.scaledRead_exact b ds v K hk,
    read_outside b ds v hw, mul_zero] at h
  exact_mod_cast h

end CP442Prune
#print axioms CP442Prune.read_outside_integer
