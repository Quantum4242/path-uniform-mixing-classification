import CP447Connect

open PathUAM.EvenFiniteInteger PathUAM.EvenFourier PathUAM.EvenHistogramRead
open CP445State CP443Coeff

namespace CP451Prune

/-- A state is realized by an actual integer vector of the required dimension.
The stored zero bin is deliberately ignored, as in CP444Support. -/
def Realized (n : ℕ) (s : State) : Prop :=
  ∃ v : Fin n → ℤ,
    s.r = (n : ℤ) - iCounts v 0 ∧
    (∀ j, j ≠ 0 → s.h j = iCounts v j) ∧
    (∀ i, (v i).natAbs ≤ s.K) ∧
    weight s = PathUAM.OddMoments.weight v

/-- Reuse the original degree-pruning theorem; no new arithmetic certificate
and no assumption that the unpruned polynomial vanishes at illegal dimensions. -/
theorem realized_zero (n : ℕ) (s : State) (hv : Realized n s)
    (hp : wordDegree s.word < weight s) : CP447Connect.value n s = 0 := by
  rcases hv with ⟨v,hr,hh,hk,hw⟩
  unfold CP447Connect.value sem
  rw [CP444Support.read_congr_positive s.b s.word s.K s.r s.h (iCounts v) hh,
    hr, CP443Histogram.read_eval_counts]
  exact CP442Prune.read_outside_integer s.b s.word v s.K hk (hw ▸ hp)

theorem pruned_row (n : ℕ) (metadata : ℕ → Meta) (i : ℕ) (row : Row)
    (hc : checkMeta metadata i row = true)
    (hp : wordDegree (metadata i).state.word < weight (metadata i).state)
    (hv : Realized n (metadata i).state) :
    CP447Connect.value n (metadata i).state =
      row.constant + CP445Rank.semRhs (n : ℤ)
        (fun j => CP447Connect.value n (metadata j).state) row.edges := by
  have hz := realized_zero n (metadata i).state hv hp
  simp only [checkMeta] at hc
  rw [if_pos hp] at hc
  simp only [Bool.and_eq_true] at hc
  have hconst : row.constant = 0 := of_decide_eq_true hc.1.1
  have he : row.edges = [] := by simpa using hc.1.2
  rw [hz,hconst,he]
  rfl

end CP451Prune
#print axioms CP451Prune.realized_zero
#print axioms CP451Prune.pruned_row
