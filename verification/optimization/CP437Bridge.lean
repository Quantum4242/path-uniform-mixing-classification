import PathUAM.PathEvenFiniteInteger
open scoped BigOperators
open PathUAM.EvenFiniteInteger PathUAM.EvenFourier PathUAM.EvenHistogramRead

namespace CP437Bridge

/-- Remove the computational guards without changing the original recurrence. -/
theorem step_exact (n : ℕ) (b d : Bool) (ds : List Bool) (K : ℕ) (h : IHist) :
    iScaledRead n b (d::ds) K h =
    iOffset b d * iScaledRead n b ds (K+degree d) h +
      ∑ k ∈ Finset.range (K+1), h k *
        (iScaledRead n b ds (K+degree d) (iTransfer h k (k+degree d)) +
         iScaledRead n b ds (K+degree d) (iTransfer h k (lower k (degree d)))) := by
  rw [iScaledRead]
  congr 1
  · by_cases hz : iOffset b d = 0 <;> simp [hz]
  · apply Finset.sum_congr rfl
    intro k _
    by_cases hz : h k = 0 <;> simp [hz]

/-- The count at zero is represented symbolically by n-r. -/
def compressedHist (n r : ℤ) (h : ℕ → ℤ) : IHist :=
  fun j => if j = 0 then n-r else h j

theorem zero_move (n r : ℤ) (h : ℕ → ℤ) (a : ℕ) (ha : a ≠ 0) :
    iTransfer (compressedHist n r h) 0 a =
      compressedHist n (r+1) (fun j => h j + iIndicator a j) := by
  funext j
  by_cases hj : j = 0
  · subst j
    simp [iTransfer, compressedHist, iIndicator, ha]
    <;> ring
  · have hz : (0 : ℕ) ≠ j := Ne.symm hj
    simp [iTransfer, compressedHist, iIndicator, hj, hz]

/-- Moving between nonzero coordinates preserves the number of nonzero entries. -/
theorem nonzero_move (n r : ℤ) (h : ℕ → ℤ) (a c : ℕ)
    (ha : a ≠ 0) (hc : c ≠ 0) :
    iTransfer (compressedHist n r h) a c =
      compressedHist n r (fun j => h j - iIndicator a j + iIndicator c j) := by
  funext j
  by_cases hj : j = 0
  · subst j
    simp [iTransfer, compressedHist, iIndicator, ha, hc]
  · simp [iTransfer, compressedHist, hj]

/-- Moving a nonzero coordinate to zero lowers the nonzero count by one. -/
theorem move_to_zero (n r : ℤ) (h : ℕ → ℤ) (a : ℕ) (ha : a ≠ 0) :
    iTransfer (compressedHist n r h) a 0 =
      compressedHist n (r-1) (fun j => h j - iIndicator a j) := by
  funext j
  by_cases hj : j = 0
  · subst j
    simp [iTransfer, compressedHist, iIndicator, ha]
    <;> ring
  · have hz : (0 : ℕ) ≠ j := Ne.symm hj
    simp [iTransfer, compressedHist, iIndicator, hj, hz]

end CP437Bridge
#print axioms CP437Bridge.step_exact
#print axioms CP437Bridge.zero_move
#print axioms CP437Bridge.nonzero_move
#print axioms CP437Bridge.move_to_zero
