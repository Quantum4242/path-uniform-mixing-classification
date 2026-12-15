import CP448Local
import CP447Connect

open scoped BigOperators Polynomial
open PathUAM.EvenFiniteInteger PathUAM.EvenFourier PathUAM.EvenHistogramRead
open CP445State CP443Coeff

namespace CP449Step

theorem termTotal_eq (n : ℕ) (ts : List Term) :
    CP447Connect.termTotal n ts = (ts.map (CP448Local.termVal n)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨s,a,b⟩
    simp only [CP447Connect.termTotal,List.map_cons,List.sum_cons,ih,
      CP448Local.termVal,CP448Local.val,CP447Connect.value]

/-- A non-pruned node follows the original recursion, including its exact
bias, zero-bin multiplicity and combined child weights. -/
theorem nonpruned (n : ℕ) (metadata : ℕ → Meta) (i : ℕ) (row : Row)
    (hs : ∀ j, CP444Support.Supported (metadata j).state.h (metadata j).state.K)
    (hc : checkMeta metadata i row = true)
    (hp : ¬ wordDegree (metadata i).state.word < weight (metadata i).state) :
    CP447Connect.value n (metadata i).state =
      row.constant + CP445Rank.semRhs (n : ℤ) (fun j => CP447Connect.value n (metadata j).state) row.edges := by
  let s := (metadata i).state
  let actual := fun j => CP447Connect.value n (metadata j).state
  change CP447Connect.value n s = row.constant + CP445Rank.semRhs (n : ℤ) actual row.edges
  cases hw : s.word with
  | nil =>
    have hc' := hc
    have hw' : (metadata i).state.word = [] := hw
    simp only [checkMeta] at hc'
    rw [if_neg hp] at hc'
    rw [hw'] at hc'
    simp only [Bool.and_eq_true] at hc'
    have hconst : row.constant = if s.r=0 then 1 else 0 := by
      have hh : decide (row.constant=if s.r=0 then 1 else 0) = true := by tauto
      exact of_decide_eq_true hh
    have he : row.edges = [] := by
      have hh : row.edges.isEmpty = true := by tauto
      simpa using hh
    rw [hconst,he]
    by_cases hr : s.r = 0 <;>
      simp [CP447Connect.value,sem,hw,CP438Polynomial.read,CP445Rank.semRhs,hr]
  | cons d ds =>
    have hc' := hc
    have hw' : (metadata i).state.word = d :: ds := hw
    simp only [checkMeta] at hc'
    rw [if_neg hp] at hc'
    rw [hw'] at hc'
    simp only [Bool.and_eq_true] at hc'
    have hconst : row.constant=0 := by
      have hh : decide (row.constant=0)=true := by tauto
      exact of_decide_eq_true hh
    have hl : links (fun j => (metadata j).state) i (terms s d ds) (metadata i).witness = true := by tauto
    have hm : checkMerged (rawEdges (terms s d ds) (metadata i).witness) row.edges = true := by tauto
    have hv : CP447Connect.value n s = CP447Connect.termTotal n (terms s d ds) := by
      rw [termTotal_eq]
      exact CP448Local.step_terms n s d ds hw
    rw [hconst,zero_add,hv,
      CP447Connect.links_sound n (fun j => (metadata j).state) i (terms s d ds)
        (metadata i).witness (fun t ht => CP448Local.terms_supported s d ds (hs i) t ht) hs hl]
    exact CP447Connect.merged_sound (n : ℤ) actual _ _ hm

end CP449Step
#print axioms CP449Step.termTotal_eq
#print axioms CP449Step.nonpruned
