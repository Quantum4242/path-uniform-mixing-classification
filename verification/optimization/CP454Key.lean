import CP453KeyBridge
import CP453RootData
import CP452Close

open scoped BigOperators
open PathUAM.EvenFiniteInteger PathUAM.EvenFourier PathUAM.EvenHistogramRead
open CP445State CP453Roots

namespace CP454Key

/-- Check the original histogram, bias, word and dimension, independently
of the already certified root-to-DAG map. -/
def checkKey (n : ℕ) (b : Bool) (ds : List Bool) (k : Key) (x : Root) : Bool :=
  decide (x.b = b ∧ x.word = ds ∧ x.K ≤ 8 ∧ x.r ≤ (n : ℤ) ∧
    x.r = (n : ℤ) - liftKey k 0 ∧
    ∀ j : Fin 9, j.val ≠ 0 → x.state.h j.val = liftKey k j.val)

theorem root_read (n : ℕ) (b : Bool) (ds : List Bool) (k : Key) (x : Root)
    (hs : ∀ j, CP444Support.Supported (CP445Meta.rowAt j).state.h (CP445Meta.rowAt j).state.K)
    (hc : checkRoot x = true) (hk : checkKey n b ds k x = true) :
    iScaledRead n b ds 8 (liftKey k) =
      CP443Coeff.eval (n : ℤ) (CP443Data.rowAt x.index).value := by
  have hh : x.b = b ∧ x.word = ds ∧ x.K ≤ 8 ∧ x.r ≤ (n : ℤ) ∧
      x.r = (n : ℤ) - liftKey k 0 ∧
      ∀ j : Fin 9, j.val ≠ 0 → x.state.h j.val = liftKey k j.val := of_decide_eq_true hk
  rcases hh with ⟨hb,hw,hK,hn,hr,hbins⟩
  have hx : CP444Support.Supported x.state.h x.state.K :=
    bins_supported x.b x.word x.K x.r x.bins
  have hhist : ∀ j, j ≠ 0 → x.state.h j = liftKey k j := by
    intro j hj
    by_cases hj9 : j < 9
    · exact hbins ⟨j,hj9⟩ hj
    · rw [hx j (by change x.K < j; omega)]
      simp [liftKey,hj9]
  have hread := CP453KeyBridge.read_at_bound n x.state 8 (liftKey k) hx hK hr hhist
  change CP447Connect.value n x.state = iScaledRead n x.b x.word 8 (liftKey k) at hread
  rw [hb,hw] at hread
  have hroot := CP453Roots.root_sound n x (hs x.index) hc
  have hrank : CP452Edges.rank x.index = x.r := by
    have hc' := hc
    simp only [checkRoot, Bool.and_eq_true] at hc'
    have h := hc'.2
    unfold checkSame at h
    have hsame := of_decide_eq_true h
    exact hsame.2.2.1
  exact hread.symm.trans (hroot.2.trans
    (CP452Close.all_legal n hs x.index hroot.1 (hrank ▸ hn)))

def rootAt (start : ℕ) (a c : Fin 4) : Root :=
  CP453RootData.rowAt (start + 4*a.val + c.val)

/-- The original integer numerator, with its original weights and words.
No polynomial recurrence is evaluated in the final finite comparison. -/
theorem numerator_eq (n : ℕ) (b : Bool) (k : Key) (start : ℕ) (target : ℤ)
    (hs : ∀ j, CP444Support.Supported (CP445Meta.rowAt j).state.h (CP445Meta.rowAt j).state.K)
    (hstart : start + 16 ≤ 576)
    (hk : ∀ a c : Fin 4, checkKey n b (termWord a ++ termWord c) k (rootAt start a c) = true)
    (he : (∑ a : Fin 4, ∑ c : Fin 4, iAmplitude n a*iAmplitude n c*
      CP443Coeff.eval (n : ℤ) (CP443Data.rowAt (rootAt start a c).index).value) = target) :
    iNumerator n b 8 (liftKey k) = target := by
  unfold iNumerator
  rw [← he]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  have hc : checkRoot (rootAt start a c) = true := by
    change CP453RootData.check (start+4*a.val+c.val) = true
    apply CP453RootData.checked_all
    have ha := a.isLt
    have hc := c.isLt
    omega
  rw [root_read n b (termWord a ++ termWord c) k (rootAt start a c) hs hc (hk a c)]

end CP454Key
#print axioms CP454Key.root_read
#print axioms CP454Key.numerator_eq
