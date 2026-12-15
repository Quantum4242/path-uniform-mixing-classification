import CP452Base
import CP452Edges
import CP449Step

open PathUAM.EvenFourier CP445State CP443Coeff

namespace CP452Close

/-- Unified semantic readout at legal dimensions. The support premise is
retained explicitly until the concrete metadata support proof is discharged. -/
theorem all_legal (n : ℕ)
    (hs : ∀ j, CP444Support.Supported (CP445Meta.rowAt j).state.h (CP445Meta.rowAt j).state.K) :
    ∀ i, i < 817 → CP452Edges.rank i ≤ (n : ℤ) →
      CP447Connect.value n (CP445Meta.rowAt i).state =
        eval (n : ℤ) (CP443Data.rowAt i).value := by
  let actual := fun i => CP447Connect.value n (CP445Meta.rowAt i).state
  let legal := fun i => CP452Edges.rank i ≤ (n : ℤ)
  apply CP451Restricted.dag_on (n : ℤ) actual legal
  · intro i hi hl
    have hc := CP447Connect.meta_all i hi
    by_cases hp : wordDegree (CP445Meta.rowAt i).state.word < weight (CP445Meta.rowAt i).state
    · apply CP451Prune.pruned_row n CP445Meta.rowAt i _ hc hp
      have hv := CP452Witness.base_sound (CP445Meta.rowAt i).state (hs i) (CP452Base.checked_all i hi)
      apply CP452Witness.extend_le _ n _ hv
      change (CP445Meta.rowAt i).state.r ≤ (n : ℤ) at hl
      omega
    · exact CP449Step.nonpruned n CP445Meta.rowAt i _ hs hc hp
  · intro i hi hl e he hn
    have hc := (List.all_eq_true.mp (CP452Edges.checked_all i hi)) e he
    exact CP452Edges.edge_legal n i e hc hl hn

end CP452Close
#print axioms CP452Close.all_legal
