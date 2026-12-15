import CP443Histogram

open scoped BigOperators Polynomial
open PathUAM.EvenFiniteInteger PathUAM.EvenFourier PathUAM.EvenHistogramRead
open CP438Polynomial

namespace CP444Support

/-- No histogram entry above the current radius is nonzero. -/
def Supported (h : IHist) (K : ℕ) : Prop := ∀ j, K < j → h j = 0

theorem supported_mono {h : IHist} {K L : ℕ}
    (hs : Supported h K) (hKL : K ≤ L) : Supported h L := by
  intro j hj
  exact hs j (lt_of_le_of_lt hKL hj)

theorem supported_transfer {h : IHist} {K L k l : ℕ}
    (hs : Supported h K) (hKL : K ≤ L) (hk : k ≤ L) (hl : l ≤ L) :
    Supported (iTransfer h k l) L := by
  intro j hj
  have hkj : k ≠ j := by omega
  have hlj : l ≠ j := by omega
  simp [iTransfer, iIndicator, hkj, hlj, hs j (by omega : K < j)]

theorem lower_le_add (k a : ℕ) : lower k a ≤ k+a := by
  simpa [lower] using Int.natAbs_sub_le (k : ℤ) (a : ℤ)

/-- The range bound is merely a support bound, not a semantic part of a state. -/
theorem read_bound (b : Bool) (ds : List Bool) (K L : ℕ)
    (r : ℤ) (h : IHist) (hKL : K ≤ L) (hs : Supported h K) :
    CP438Polynomial.read b ds K r h = CP438Polynomial.read b ds L r h := by
  induction ds generalizing K L r h with
  | nil => rfl
  | cons d ds ih =>
    let a := degree d
    have hKL' : K+a ≤ L+a := Nat.add_le_add_right hKL a
    have hK' : K ≤ K+a := by omega
    have h0 := ih (K:=K+a) (L:=L+a) (r:=r) (h:=h)
      hKL' (supported_mono hs hK')
    change Polynomial.C (iOffset b d) * CP438Polynomial.read b ds (K+a) r h +
      (∑ k ∈ Finset.range (K+1), count r h k *
        (CP438Polynomial.read b ds (K+a) (moveRank r k (k+a)) (iTransfer h k (k+a)) +
         CP438Polynomial.read b ds (K+a) (moveRank r k (lower k a)) (iTransfer h k (lower k a)))) =
      Polynomial.C (iOffset b d) * CP438Polynomial.read b ds (L+a) r h +
      (∑ k ∈ Finset.range (L+1), count r h k *
        (CP438Polynomial.read b ds (L+a) (moveRank r k (k+a)) (iTransfer h k (k+a)) +
         CP438Polynomial.read b ds (L+a) (moveRank r k (lower k a)) (iTransfer h k (lower k a))))
    rw [h0]
    congr 1
    calc
      _ = ∑ k ∈ Finset.range (K+1), count r h k *
          (CP438Polynomial.read b ds (L+a) (moveRank r k (k+a)) (iTransfer h k (k+a)) +
           CP438Polynomial.read b ds (L+a) (moveRank r k (lower k a)) (iTransfer h k (lower k a))) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hk' : k ≤ K := by have := Finset.mem_range.mp hk; omega
        have hup : k+a ≤ K+a := Nat.add_le_add_right hk' a
        have hlo : lower k a ≤ K+a := (lower_le_add k a).trans hup
        rw [ih (K:=K+a) (L:=L+a) (r:=moveRank r k (k+a)) (h:=iTransfer h k (k+a))
          hKL' (supported_transfer hs hK' (by omega) hup),
          ih (K:=K+a) (L:=L+a) (r:=moveRank r k (lower k a)) (h:=iTransfer h k (lower k a))
          hKL' (supported_transfer hs hK' (by omega) hlo)]
      _ = _ := by
        apply Finset.sum_subset
        · exact Finset.range_mono (by omega)
        · intro k _ hnot
          have hbig : K < k := by
            have hn : ¬ k < K+1 := fun hk => hnot (Finset.mem_range.mpr hk)
            omega
          have hk0 : k ≠ 0 := by omega
          simp [count, hk0, hs k hbig]

/-- The discarded stored zero bin can change freely: its true value is X-r. -/
theorem read_congr_positive (b : Bool) (ds : List Bool) (K : ℕ)
    (r : ℤ) (h g : IHist) (he : ∀ j, j ≠ 0 → h j = g j) :
    CP438Polynomial.read b ds K r h = CP438Polynomial.read b ds K r g := by
  induction ds generalizing K r h g with
  | nil => rfl
  | cons d ds ih =>
    simp only [CP438Polynomial.read]
    rw [ih (K:=K+degree d) (r:=r) (h:=h) (g:=g) he]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    have hc : count r h k = count r g k := by
      by_cases hk : k=0
      · simp [count,hk]
      · simp [count,hk,he k hk]
    have ht (l : ℕ) : ∀ j, j ≠ 0 → iTransfer h k l j = iTransfer g k l j := by
      intro j hj
      simp only [iTransfer, he j hj]
    rw [hc, ih (K:=K+degree d) (r:=moveRank r k (k+degree d)) (h:=iTransfer h k (k+degree d))
      (g:=iTransfer g k (k+degree d)) (ht _),
      ih (K:=K+degree d) (r:=moveRank r k (lower k (degree d))) (h:=iTransfer h k (lower k (degree d)))
      (g:=iTransfer g k (lower k (degree d))) (ht _)]

/-- A verified support set gives the sparse one-step recurrence. -/
theorem read_sparse (b d : Bool) (ds : List Bool) (K : ℕ)
    (r : ℤ) (h : IHist) (s : Finset ℕ)
    (hsub : s ⊆ Finset.range (K+1))
    (hzero : ∀ k ∈ Finset.range (K+1), k ∉ s → count r h k = 0) :
    CP438Polynomial.read b (d::ds) K r h =
      Polynomial.C (iOffset b d) * CP438Polynomial.read b ds (K+degree d) r h +
      ∑ k ∈ s, count r h k *
        (CP438Polynomial.read b ds (K+degree d) (moveRank r k (k+degree d)) (iTransfer h k (k+degree d)) +
         CP438Polynomial.read b ds (K+degree d) (moveRank r k (lower k (degree d))) (iTransfer h k (lower k (degree d)))) := by
  rw [CP438Polynomial.read]
  congr 1
  symm
  apply Finset.sum_subset hsub
  intro k hk hnot
  rw [hzero k hk hnot, zero_mul]

end CP444Support
#print axioms CP444Support.supported_mono
#print axioms CP444Support.supported_transfer
#print axioms CP444Support.lower_le_add
#print axioms CP444Support.read_bound
#print axioms CP444Support.read_congr_positive
#print axioms CP444Support.read_sparse
