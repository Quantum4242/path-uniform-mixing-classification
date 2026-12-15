import CP451Prune

open scoped BigOperators
open PathUAM.EvenFiniteInteger PathUAM.EvenFourier PathUAM.EvenHistogramRead
open CP445State CP451Prune

namespace CP452Witness

/-- Extend a genuine vector by zero coordinates, preserving all nonzero bins. -/
theorem extend (m t : ℕ) (s : State) (hv : Realized m s) :
    Realized (m+t) s := by
  rcases hv with ⟨v,hr,hh,hk,hw⟩
  let u : Fin (m+t) → ℤ := Fin.addCases v (fun _ => 0)
  have hz : iCounts u 0 = iCounts v 0 + (t : ℤ) := by
    unfold iCounts
    rw [Fin.sum_univ_add]
    simp [u, iIndicator]
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · rw [hz, Nat.cast_add, hr]
    ring
  · intro j hj
    rw [hh j hj]
    unfold iCounts
    rw [Fin.sum_univ_add]
    simp [u, iIndicator, hj, Ne.symm hj]
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [u] using hk j
    · simp [u]
  · rw [hw]
    simp [PathUAM.OddMoments.weight, u, Fin.sum_univ_add]

theorem extend_le (m n : ℕ) (s : State) (hv : Realized m s) (hm : m ≤ n) :
    Realized n s := by
  simpa only [Nat.add_sub_of_le hm] using extend m (n-m) s hv

def baseVec (s : State) : Fin s.r.toNat → ℤ :=
  let xs := (List.range (s.K+1)).flatMap (fun k =>
    if k = 0 then [] else List.replicate (s.h k).toNat (k : ℤ))
  fun i => xs[i.val]?.getD 0

def baseCheck (s : State) : Bool :=
  decide (s.r = (s.r.toNat : ℤ) - iCounts (baseVec s) 0 ∧
    (∀ j : Fin (s.K+1), j.val ≠ 0 → s.h j.val = iCounts (baseVec s) j.val) ∧
    (∀ i, (baseVec s i).natAbs ≤ s.K) ∧
    weight s = PathUAM.OddMoments.weight (baseVec s))

theorem base_sound (s : State) (hs : CP444Support.Supported s.h s.K)
    (hc : baseCheck s = true) : Realized s.r.toNat s := by
  have h : s.r = (s.r.toNat : ℤ) - iCounts (baseVec s) 0 ∧
    (∀ j : Fin (s.K+1), j.val ≠ 0 → s.h j.val = iCounts (baseVec s) j.val) ∧
    (∀ i, (baseVec s i).natAbs ≤ s.K) ∧
    weight s = PathUAM.OddMoments.weight (baseVec s) := of_decide_eq_true hc
  rcases h with ⟨hr,hh,hk,hw⟩
  refine ⟨baseVec s,hr,?_,hk,hw⟩
  intro j hj
  by_cases hle : j < s.K+1
  · exact hh ⟨j,hle⟩ hj
  · rw [hs j (by omega)]
    symm
    unfold iCounts
    apply Finset.sum_eq_zero
    intro i _
    have hi : (baseVec s i).natAbs ≠ j := by have := hk i; omega
    simp [iIndicator,hi]

end CP452Witness
#print axioms CP452Witness.extend
#print axioms CP452Witness.extend_le
#print axioms CP452Witness.base_sound
