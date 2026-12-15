import CP452Close
import CP453Support

namespace CP453Close
theorem all_legal (n : ℕ) :
    ∀ i, i < 817 → CP452Edges.rank i ≤ (n : ℤ) →
      CP447Connect.value n (CP445Meta.rowAt i).state =
        CP443Coeff.eval (n : ℤ) (CP443Data.rowAt i).value :=
  CP452Close.all_legal n CP453Support.all_supported

end CP453Close
#print axioms CP453Close.all_legal
