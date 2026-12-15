import CP437Bridge
import Mathlib

open scoped BigOperators Polynomial
open PathUAM.EvenFiniteInteger PathUAM.EvenFourier PathUAM.EvenHistogramRead

namespace CP438Polynomial

noncomputable section

/-- The multiplicity of zero is X-r; every other count is constant. -/
def count (r : ℤ) (h : IHist) (k : ℕ) : Polynomial ℤ :=
  if k = 0 then Polynomial.X - Polynomial.C r else Polynomial.C (h k)

/-- Move a single coordinate from k to l. The nonzero population changes
exactly when one of the endpoints is zero. -/
def moveRank (r : ℤ) (k l : ℕ) : ℤ :=
  r + iIndicator k 0 - iIndicator l 0

theorem transfer_compressed (n r : ℤ) (h : IHist) (k l : ℕ) :
    iTransfer (CP437Bridge.compressedHist n r h) k l =
      CP437Bridge.compressedHist n (moveRank r k l) (iTransfer h k l) := by
  funext j
  by_cases hj : j = 0
  · subst j
    simp only [iTransfer, CP437Bridge.compressedHist, if_pos rfl, moveRank]
    ring
  · simp [iTransfer, CP437Bridge.compressedHist, hj]

theorem eval_count (n r : ℤ) (h : IHist) (k : ℕ) :
    Polynomial.eval n (count r h k) = CP437Bridge.compressedHist n r h k := by
  by_cases hk : k = 0 <;> simp [count, CP437Bridge.compressedHist, hk]

/-- Unpruned symbolic recurrence. There is no dimension parameter: n only
appears later as an evaluation argument. This is the semantic reference,
not yet the efficient certificate checker. -/
def read (b : Bool) : List Bool → ℕ → ℤ → IHist → Polynomial ℤ
  | [], _, r, _ => if r = 0 then 1 else 0
  | d::ds, K, r, h =>
    Polynomial.C (iOffset b d) * read b ds (K+degree d) r h +
      ∑ k ∈ Finset.range (K+1), count r h k *
        (read b ds (K+degree d) (moveRank r k (k+degree d))
           (iTransfer h k (k+degree d)) +
         read b ds (K+degree d) (moveRank r k (lower k (degree d)))
           (iTransfer h k (lower k (degree d))))

private theorem eval_finset {ι : Type*} (n : ℤ) (s : Finset ι)
    (f : ι → Polynomial ℤ) :
    Polynomial.eval n (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.eval n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi, Polynomial.eval_add, ih]

/-- Stronger than a theorem for valid histograms: arbitrary integer counts
are permitted, since the recurrence is an algebraic identity. No pruning,
tables, or computed values are assumed. -/
theorem read_eval (n : ℕ) (b : Bool) (ds : List Bool) (K : ℕ)
    (r : ℤ) (h : IHist) :
    Polynomial.eval (n : ℤ) (read b ds K r h) =
      iScaledRead n b ds K (CP437Bridge.compressedHist (n : ℤ) r h) := by
  induction ds generalizing K r h with
  | nil =>
    by_cases hr : r = 0
    · simp [read, iScaledRead, CP437Bridge.compressedHist, hr]
    · have hh : (n : ℤ) - r ≠ (n : ℤ) := by omega
      simp [read, iScaledRead, CP437Bridge.compressedHist, hr, hh]
  | cons d ds ih =>
    rw [read, CP437Bridge.step_exact, Polynomial.eval_add, Polynomial.eval_mul, eval_finset]
    rw [Polynomial.eval_C, ih]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    simp only [Polynomial.eval_mul, Polynomial.eval_add, ih, eval_count,
      transfer_compressed]

end
end CP438Polynomial
#print axioms CP438Polynomial.transfer_compressed
#print axioms CP438Polynomial.eval_count
#print axioms CP438Polynomial.read_eval
