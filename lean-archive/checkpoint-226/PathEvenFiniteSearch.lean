import PathUAM.PathEvenFinitePrune
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-! An executable complete branch-and-bound enumeration of the free
integer coordinates. No arbitrary finite search cutoff or external
claim of completeness is used. The recursion is structural on the
number of remaining free coordinates. -/
namespace PathUAM.EvenFinitePrune
open scoped BigOperators

def absSum {n : ℕ} (x : Fin n → ℤ) : ℕ := ∑ j,(x j).natAbs

def pivotAt {r d : ℕ} (A : Fin r → Fin d → ℤ)
    (P : Fin r → ℤ) (x : Fin d → ℤ) : Fin r → ℤ :=
  fun i => P i+∑ j,A i j*x j

def maxColumn {r d : ℕ} (A : Fin r → Fin d → ℤ) (i : Fin r) : ℕ :=
  Finset.univ.sup (fun j => (A i j).natAbs)

def lower {r d : ℕ} (A : Fin r → Fin d → ℤ) (P : Fin r → ℤ) (B : ℕ) : ℕ :=
  ∑ i,(P i).natAbs-B*maxColumn A i

def choices (B : ℕ) : List ℤ :=
  (List.range (2*B+1)).map (fun k => (k:ℤ)-(B:ℤ))

theorem abs_le_of_mem_choices (B : ℕ) (t : ℤ) (ht : t∈choices B) :
    t.natAbs≤B := by
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
  have hk' := List.mem_range.mp hk
  by_cases h : 0≤(k:ℤ)-(B:ℤ)
  · have hz := Int.natAbs_of_nonneg h
    omega
  · have hz := Int.natAbs_of_nonneg (show 0≤-((k:ℤ)-(B:ℤ)) by omega)
    rw [Int.natAbs_neg] at hz
    omega

theorem mem_choices_of_abs_le (B : ℕ) (t : ℤ) (ht : t.natAbs≤B) :
    t∈choices B := by
  have hb : -(B:ℤ)≤t ∧ t≤B := by
    by_cases h : 0≤t
    · have hz := Int.natAbs_of_nonneg h
      omega
    · have hz := Int.natAbs_of_nonneg (show 0≤-t by omega)
      rw [Int.natAbs_neg] at hz
      omega
  have hn : 0≤t+(B:ℤ) := by omega
  have hz := Int.toNat_of_nonneg hn
  refine List.mem_map.mpr ⟨(t+(B:ℤ)).toNat, List.mem_range.mpr (by omega),?_⟩
  omega

/-- The same pruning inequality as in CP223, with the maximum computed
from the actual remaining coefficient columns. -/
theorem lower_le_pivot {r d : ℕ} (A : Fin r → Fin d → ℤ)
    (P : Fin r → ℤ) (x : Fin d → ℤ) (B : ℕ)
    (hx : absSum x≤B) :
    lower A P B≤absSum (pivotAt A P x) := by
  apply prune_lower_bound Finset.univ A x P (pivotAt A P x) (maxColumn A) B
  · exact hx
  · intro i j hj
    exact Finset.le_sup hj
  · intro i
    rfl

def searchFree {r : ℕ} : (d : ℕ) → (Fin r → Fin d → ℤ) →
    (Fin r → ℤ) → ℕ → List (Fin d → ℤ)
  | 0, _, P, B => if absSum P≤B then [fun j => Fin.elim0 j] else []
  | d+1, A, P, B =>
    if lower A P B≤B then
      (choices B).flatMap (fun t =>
        (searchFree d (fun i j => A i j.succ)
          (fun i => P i+A i 0*t) (B-t.natAbs)).map (Fin.cons t))
    else []

theorem absSum_tail {d : ℕ} (x : Fin (d+1) → ℤ) :
    absSum x=(x 0).natAbs+absSum (Fin.tail x) := by
  simp [absSum,Fin.sum_univ_succ,Fin.tail]

theorem pivot_tail {r d : ℕ} (A : Fin r → Fin (d+1) → ℤ)
    (P : Fin r → ℤ) (x : Fin (d+1) → ℤ) :
    pivotAt (fun i j => A i j.succ) (fun i => P i+A i 0*x 0)
      (Fin.tail x)=pivotAt A P x := by
  funext i
  simp only [pivotAt,Fin.sum_univ_succ,Fin.tail]
  ring

/-- Every vector meeting the total free-plus-pivot weight constraint
survives each pruning step and occurs in the executable list. -/
theorem searchFree_complete {r : ℕ} (d : ℕ) (A : Fin r → Fin d → ℤ)
    (P : Fin r → ℤ) (B : ℕ) (x : Fin d → ℤ)
    (h : absSum x+absSum (pivotAt A P x)≤B) :
    x∈searchFree d A P B := by
  induction d generalizing B with
  | zero =>
    have hp : absSum P≤B := by simpa [absSum,pivotAt] using h
    rw [searchFree,if_pos hp]
    apply List.mem_singleton.mpr
    funext j
    exact Fin.elim0 j
  | succ d ih =>
    have hx : absSum x≤B := by omega
    have hp : absSum (pivotAt A P x)≤B := by omega
    have hl := (lower_le_pivot A P x B hx).trans hp
    rw [searchFree,if_pos hl]
    refine List.mem_flatMap.mpr ⟨x 0, mem_choices_of_abs_le B (x 0) (by rw [absSum_tail] at hx; omega),?_⟩
    apply List.mem_map.mpr
    refine ⟨Fin.tail x,?_,Fin.cons_self_tail x⟩
    apply ih
    rw [pivot_tail]
    rw [absSum_tail] at h
    omega

/-- Conversely every vector returned by the executable list satisfies
the original total weight constraint. In particular pruning does not
introduce extra spurious solutions. -/
theorem searchFree_sound {r : ℕ} (d : ℕ) (A : Fin r → Fin d → ℤ)
    (P : Fin r → ℤ) (B : ℕ) (x : Fin d → ℤ)
    (h : x∈searchFree d A P B) :
    absSum x+absSum (pivotAt A P x)≤B := by
  induction d generalizing B with
  | zero =>
    by_cases hp : absSum P≤B
    · simpa [absSum,pivotAt] using hp
    · simp [searchFree,hp] at h
  | succ d ih =>
    by_cases hl : lower A P B≤B
    · rw [searchFree,if_pos hl] at h
      obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp h
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
      have ht' := abs_le_of_mem_choices B t ht
      have hh := ih (fun i j => A i j.succ) (fun i => P i+A i 0*t) (B-t.natAbs) y hy
      have he := pivot_tail A P (Fin.cons t y)
      simp only [Fin.cons_zero,Fin.tail_cons] at he
      rw [he] at hh
      rw [absSum_tail,Fin.cons_zero,Fin.tail_cons]
      omega
    · simp [searchFree,hl] at h

theorem searchFree_spec {r : ℕ} (d : ℕ) (A : Fin r → Fin d → ℤ)
    (P : Fin r → ℤ) (B : ℕ) (x : Fin d → ℤ) :
    x∈searchFree d A P B ↔ absSum x+absSum (pivotAt A P x)≤B :=
  ⟨searchFree_sound d A P B x,searchFree_complete d A P B x⟩

end PathUAM.EvenFinitePrune
#print axioms PathUAM.EvenFinitePrune.abs_le_of_mem_choices
#print axioms PathUAM.EvenFinitePrune.mem_choices_of_abs_le
#print axioms PathUAM.EvenFinitePrune.lower_le_pivot
#print axioms PathUAM.EvenFinitePrune.absSum_tail
#print axioms PathUAM.EvenFinitePrune.pivot_tail
#print axioms PathUAM.EvenFinitePrune.searchFree_complete
#print axioms PathUAM.EvenFinitePrune.searchFree_sound
#print axioms PathUAM.EvenFinitePrune.searchFree_spec
