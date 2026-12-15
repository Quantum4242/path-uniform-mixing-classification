import CP447Connect

namespace CP453Roots
open CP445State

structure Root where
  b : Bool
  word : List Bool
  K : ℕ
  r : ℤ
  bins : List ℤ
  index : ℕ

def Root.state (x : Root) : State := ofBins x.b x.word x.K x.r x.bins

def checkRoot (x : Root) : Bool :=
  decide (x.index < 817) && checkSame (CP445Meta.rowAt x.index).state x.state

theorem root_sound (n : ℕ) (x : Root)
    (hs : CP444Support.Supported (CP445Meta.rowAt x.index).state.h (CP445Meta.rowAt x.index).state.K)
    (hc : checkRoot x = true) :
    x.index < 817 ∧ CP447Connect.value n x.state =
      CP447Connect.value n (CP445Meta.rowAt x.index).state := by
  simp only [checkRoot, Bool.and_eq_true] at hc
  refine ⟨of_decide_eq_true hc.1, ?_⟩
  have he := same_sound (CP445Meta.rowAt x.index).state x.state hs
    (bins_supported x.b x.word x.K x.r x.bins) hc.2
  simp only [CP447Connect.value, he]

end CP453Roots
#print axioms CP453Roots.root_sound
