import CP447Connect

open PathUAM.EvenFiniteInteger PathUAM.EvenFourier PathUAM.EvenHistogramRead
open CP445State

namespace CP453KeyBridge

theorem compressed_exact (n : ℕ) (h : IHist) :
    CP437Bridge.compressedHist (n : ℤ) ((n : ℤ)-h 0) h = h := by
  funext j
  by_cases hj : j = 0
  · subst j
    simp [CP437Bridge.compressedHist]
  · simp [CP437Bridge.compressedHist,hj]

/-- Restore the original radius and the original zero bin; no arithmetic
coefficient or root identity is assumed. -/
theorem read_at_bound (n : ℕ) (s : State) (K : ℕ) (h : IHist)
    (hs : CP444Support.Supported s.h s.K) (hK : s.K ≤ K)
    (hr : s.r = (n : ℤ)-h 0)
    (hh : ∀ j, j ≠ 0 → s.h j = h j) :
    CP447Connect.value n s = iScaledRead n s.b s.word K h := by
  unfold CP447Connect.value sem
  rw [CP444Support.read_bound s.b s.word s.K K s.r s.h hK hs,
    CP444Support.read_congr_positive s.b s.word K s.r s.h h hh,
    CP438Polynomial.read_eval, hr, compressed_exact]

end CP453KeyBridge
#print axioms CP453KeyBridge.compressed_exact
#print axioms CP453KeyBridge.read_at_bound
