import CP438Polynomial
import CP442Prune

open PathUAM.EvenFiniteInteger PathUAM.EvenFourier

namespace CP443Histogram

theorem compressed_counts {n : ℕ} (v : Fin n → ℤ) :
    CP437Bridge.compressedHist (n : ℤ) ((n : ℤ)-iCounts v 0) (iCounts v) =
      iCounts v := by
  funext j
  by_cases hj : j = 0
  · subst j
    simp [CP437Bridge.compressedHist]
  · simp [CP437Bridge.compressedHist, hj]

theorem read_eval_counts {n : ℕ} (b : Bool) (ds : List Bool) (K : ℕ)
    (v : Fin n → ℤ) :
    Polynomial.eval (n : ℤ)
      (CP438Polynomial.read b ds K ((n : ℤ)-iCounts v 0) (iCounts v)) =
      iScaledRead n b ds K (iCounts v) := by
  rw [CP438Polynomial.read_eval, compressed_counts]

theorem read_eval_key {n : ℕ} (b : Bool) (ds : List Bool) (K : ℕ)
    (v : Fin n → ℤ) (hw : PathUAM.OddMoments.weight v ≤ 8) :
    Polynomial.eval (n : ℤ)
      (CP438Polynomial.read b ds K ((n : ℤ)-liftKey (key v) 0) (liftKey (key v))) =
      iScaledRead n b ds K (iCounts v) := by
  rw [liftKey_exact v hw]
  exact read_eval_counts b ds K v

theorem read_eval_key_zero {n : ℕ} (b : Bool) (ds : List Bool) (K : ℕ)
    (v : Fin n → ℤ) (hw : PathUAM.OddMoments.weight v ≤ 8)
    (hk : ∀ i, (v i).natAbs ≤ K)
    (hout : wordDegree ds < PathUAM.OddMoments.weight v) :
    Polynomial.eval (n : ℤ)
      (CP438Polynomial.read b ds K ((n : ℤ)-liftKey (key v) 0) (liftKey (key v))) = 0 := by
  rw [read_eval_key b ds K v hw]
  exact CP442Prune.read_outside_integer b ds v K hk hout

end CP443Histogram
#print axioms CP443Histogram.compressed_counts
#print axioms CP443Histogram.read_eval_counts
#print axioms CP443Histogram.read_eval_key
#print axioms CP443Histogram.read_eval_key_zero
