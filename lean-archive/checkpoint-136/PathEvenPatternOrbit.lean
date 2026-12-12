import PathUAM.PathEvenMarkCoverage

/-! DP III §5. Equality of absolute coefficient histograms implies equality
of the complete signed error cost. The fiber equivalence works in every
finite dimension, including empty fibers. No relation counts are assumed
or certified by this module. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenPatternOrbit
open EvenPatternSymmetry
variable {n : ℕ}

abbrev Vec (n : ℕ) := Fin n → ℤ

def magnitude (v : Vec n) (i : Fin n) : ℕ := (v i).natAbs

def histogram (v : Vec n) (k : ℕ) : ℕ :=
  Fintype.card {i : Fin n // magnitude v i = k}

-- The disjoint union of all magnitude fibers is the original index set.
def fiberSplit (f : Fin n → ℕ) : Fin n ≃ (Σ k : ℕ, {i : Fin n // f i = k}) where
  toFun i := ⟨f i,⟨i,rfl⟩⟩
  invFun x := x.2.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨k,i,h⟩
    cases h
    rfl

-- Equal cardinalities of the fibers give a matching of coordinates;
-- no ordering or distinctness of the nonzero values is necessary.
def fiberMatch (u v : Vec n) (h : ∀ k, histogram u k = histogram v k) :
    (Σ k : ℕ, {i : Fin n // magnitude u i = k}) ≃
      (Σ k : ℕ, {i : Fin n // magnitude v i = k}) := by
  classical
  let E (k : ℕ) : {i : Fin n // magnitude u i = k} ≃ {i : Fin n // magnitude v i = k} :=
    Fintype.equivOfCardEq (h k)
  exact {
    toFun := fun x => ⟨x.1,E x.1 x.2⟩
    invFun := fun x => ⟨x.1,(E x.1).symm x.2⟩
    left_inv := by rintro ⟨k,i⟩; simp
    right_inv := by rintro ⟨k,i⟩; simp }

def matchPerm (u v : Vec n) (h : ∀ k, histogram u k = histogram v k) : Equiv.Perm (Fin n) :=
  (fiberSplit (magnitude u)).trans ((fiberMatch u v h).trans (fiberSplit (magnitude v)).symm)

theorem match_magnitude (u v : Vec n) (h : ∀ k, histogram u k = histogram v k) (i : Fin n) :
    magnitude v (matchPerm u v h i) = magnitude u i := by
  change magnitude v ((fiberMatch u v h ⟨magnitude u i,⟨i,rfl⟩⟩).2.1) = magnitude u i
  exact (fiberMatch u v h ⟨magnitude u i,⟨i,rfl⟩⟩).2.2

-- Equal magnitudes imply equality after choosing a sign independently at
-- each coordinate. This also handles zero coordinates.
theorem orbit_of_histogram (u v : Vec n) (h : ∀ k, histogram u k = histogram v k) :
    ∃ (e : Equiv.Perm (Fin n)) (s : Fin n → Bool), move e s v = u := by
  classical
  let e := matchPerm u v h
  let s : Fin n → Bool := fun i => decide (v (e i) ≠ u i)
  refine ⟨e,s,?_⟩
  funext i
  have hm := match_magnitude u v h i
  change (v (e i)).natAbs = (u i).natAbs at hm
  by_cases he : v (e i) = u i
  · simp [move,sign,s,he]
  · have hn : -v (e i) = u i := by omega
    simp [move,sign,s,he,hn]

theorem fullCost_eq_of_histogram (b : Bool) (u v : Vec n)
    (h : ∀ k, histogram u k = histogram v k) :
    EvenSignedCost.fullCost b u = EvenSignedCost.fullCost b v := by
  obtain ⟨e,s,he⟩ := orbit_of_histogram u v h
  rw [← he,EvenMarkCoverage.fullCost_move]

-- Only the 0,1,2 fibers need comparison for the seven patterns in the
-- paper. All larger fibers are empty. Counts include zero coordinates.
theorem histogram_zero_above_two (v : Vec n) (hv : ∀ i, magnitude v i ≤ 2)
    (k : ℕ) (hk : 2 < k) : histogram v k = 0 := by
  classical
  letI : IsEmpty {i : Fin n // magnitude v i = k} := ⟨fun i => by
    have h := hv i.1
    rw [i.2] at h
    omega⟩
  simp [histogram]

theorem fullCost_eq_of_three_counts (b : Bool) (u v : Vec n)
    (hu : ∀ i, magnitude u i ≤ 2) (hv : ∀ i, magnitude v i ≤ 2)
    (h0 : histogram u 0 = histogram v 0)
    (h1 : histogram u 1 = histogram v 1)
    (h2 : histogram u 2 = histogram v 2) :
    EvenSignedCost.fullCost b u = EvenSignedCost.fullCost b v := by
  apply fullCost_eq_of_histogram
  intro k
  rcases k with _ | _ | _ | k
  · exact h0
  · exact h1
  · exact h2
  · rw [histogram_zero_above_two u hu _ (by omega),histogram_zero_above_two v hv _ (by omega)]

-- Relate the type-valued fibers to the ordinary finite set counts
-- used in the short-relation classification.
theorem histogram_eq_filter_card (v : Vec n) (k : ℕ) :
    histogram v k = (Finset.univ.filter (fun i : Fin n => magnitude v i = k)).card := by
  classical
  let E : {i : Fin n // magnitude v i = k} ≃
      ↥(Finset.univ.filter (fun i : Fin n => magnitude v i = k)) :=
    { toFun := fun i => ⟨i.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.2⟩⟩
      invFun := fun i => ⟨i.1,(Finset.mem_filter.mp i.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold histogram
  rw [Fintype.card_congr E]
  simp

-- The three fibers cover every coordinate exactly once when magnitudes
-- are bounded by two. This derives the zero count from the two nonzero
-- counts, without needing to carry another classification hypothesis.
def smallFiberSplit (v : Vec n) (h : ∀ i, magnitude v i ≤ 2) :
    Fin n ≃ (Σ k : Fin 3, {i : Fin n // magnitude v i = k.val}) where
  toFun i := ⟨⟨magnitude v i,by have hi := h i; omega⟩,⟨i,rfl⟩⟩
  invFun x := x.2.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨k,hk⟩,i,hi⟩
    cases hi
    rfl

theorem histogram_three_sum (v : Vec n) (h : ∀ i, magnitude v i ≤ 2) :
    histogram v 0 + histogram v 1 + histogram v 2 = n := by
  have hc := Fintype.card_congr (smallFiberSplit v h)
  rw [Fintype.card_fin,Fintype.card_sigma] at hc
  change n = ∑ k : Fin 3, histogram v k.val at hc
  simp [Fin.sum_univ_succ] at hc
  omega

theorem fullCost_eq_of_two_counts (b : Bool) (u v : Vec n)
    (hu : ∀ i, magnitude u i ≤ 2) (hv : ∀ i, magnitude v i ≤ 2)
    (h1 : histogram u 1 = histogram v 1)
    (h2 : histogram u 2 = histogram v 2) :
    EvenSignedCost.fullCost b u = EvenSignedCost.fullCost b v := by
  have hU := histogram_three_sum u hu
  have hV := histogram_three_sum v hv
  exact fullCost_eq_of_three_counts b u v hu hv (by omega) h1 h2

end PathUAM.EvenPatternOrbit
#print axioms PathUAM.EvenPatternOrbit.match_magnitude
#print axioms PathUAM.EvenPatternOrbit.orbit_of_histogram
#print axioms PathUAM.EvenPatternOrbit.fullCost_eq_of_histogram
#print axioms PathUAM.EvenPatternOrbit.histogram_zero_above_two
#print axioms PathUAM.EvenPatternOrbit.fullCost_eq_of_three_counts
#print axioms PathUAM.EvenPatternOrbit.histogram_eq_filter_card
#print axioms PathUAM.EvenPatternOrbit.histogram_three_sum
#print axioms PathUAM.EvenPatternOrbit.fullCost_eq_of_two_counts
