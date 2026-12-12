import PathUAM.PathEvenHistogramRead

/-! DP III §5: exact multiplicities of single and distinct-pair shifts,
expressed in magnitude histograms. The diagonal is subtracted before
halving the ordered pair count. No particular Fourier coefficient is assumed. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenShiftMultiplicity
open EvenFourier EvenHistogramRead
variable {n : ℕ}

-- Ordered distinct coordinate pairs have count h(k)(h(l)-δ(k,l)).
-- This holds for any real function of the two magnitude classes.
theorem ordered_distinct_sum (v : Vec n) (K : ℕ)
    (hk : ∀ i, (v i).natAbs≤K) (f : ℕ → ℕ → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, if i=j then 0 else f (v i).natAbs (v j).natAbs) =
      ∑ k ∈ Finset.range (K+1), ∑ l ∈ Finset.range (K+1),
        counts v k*(counts v l-indicator k l)*f k l := by
  classical
  have hinner (i : Fin n) :
      (∑ j : Fin n, if i=j then 0 else f (v i).natAbs (v j).natAbs) =
        (∑ j : Fin n, f (v i).natAbs (v j).natAbs)-f (v i).natAbs (v i).natAbs := by
    calc
      _ = ∑ j : Fin n, (f (v i).natAbs (v j).natAbs -
          if j=i then f (v i).natAbs (v j).natAbs else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : i=j
        · subst j; simp
        · simp [h,Ne.symm h]
      _ = _ := by rw [Finset.sum_sub_distrib]; simp
  let g (k : ℕ) := (∑ l ∈ Finset.range (K+1), counts v l*f k l)-f k k
  calc
    _ = ∑ i : Fin n, g (v i).natAbs := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hinner]
      unfold g
      rw [group_counts v K hk (f (v i).natAbs)]
    _ = ∑ k ∈ Finset.range (K+1), counts v k*g k := group_counts v K hk g
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk'
      have hdiag : (∑ l ∈ Finset.range (K+1), indicator k l*f k l)=f k k := by
        rw [Finset.sum_eq_single k]
        · simp [indicator]
        · intro l _ h; simp [indicator,Ne.symm h]
        · intro h; exact False.elim (h hk')
      unfold g
      rw [← hdiag,← Finset.sum_sub_distrib,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      ring

-- The symmetric ordered sum is exactly twice the strict triangular sum.
theorem triangular_twice {m : ℕ} (F : Fin m → Fin m → ℝ)
    (hs : ∀ i j, F i j=F j i) :
    2*(∑ i : Fin m, ∑ j : Fin m, if i<j then F i j else 0) =
      ∑ i : Fin m, ∑ j : Fin m, if i=j then 0 else F i j := by
  classical
  have h (i j : Fin m) : (if i=j then 0 else F i j) =
      (if i<j then F i j else 0)+(if j<i then F j i else 0) := by
    rcases lt_trichotomy i j with h|rfl|h
    · simp [h,ne_of_lt h,not_lt_of_ge (le_of_lt h)]
    · simp
    · simp [h,ne_of_gt h,not_lt_of_ge (le_of_lt h),hs i j]
  simp_rw [h,Finset.sum_add_distrib]
  have hswap : (∑ i : Fin m, ∑ j : Fin m, if j<i then F j i else 0) =
      ∑ j : Fin m, ∑ i : Fin m, if j<i then F j i else 0 := Finset.sum_comm
  rw [hswap]
  ring

def singleClass (h : Hist) (d : ℕ) (g : Hist → ℝ) (k : ℕ) : ℝ :=
  g (transfer h k (k+d))+g (transfer h k (lower k d))

theorem single_shift_sum (v : Vec n) (d : Bool) (K : ℕ)
    (hk : ∀ i, (v i).natAbs≤K) (g : Hist → ℝ) :
    (∑ i : Fin n, (g (counts (v+shift d i))+g (counts (v-shift d i)))) =
      ∑ k ∈ Finset.range (K+1), counts v k*singleClass (counts v) (degree d) g k := by
  calc
    _ = ∑ i : Fin n, singleClass (counts v) (degree d) g (v i).natAbs := by
      apply Finset.sum_congr rfl
      intro i _
      exact shift_counts_pair v d i g
    _ = _ := group_counts v K hk (singleClass (counts v) (degree d) g)

private theorem transfer_comm (h : Hist) (k a l b : ℕ) :
    transfer (transfer h k a) l b = transfer (transfer h l b) k a := by
  funext j
  unfold transfer
  ring

def pairClass (h : Hist) (g : Hist → ℝ) (k l : ℕ) : ℝ :=
  (g (transfer (transfer h k (k+1)) l (l+1))+
   g (transfer (transfer h k (k+1)) l (lower l 1)))+
  (g (transfer (transfer h k (lower k 1)) l (l+1))+
   g (transfer (transfer h k (lower k 1)) l (lower l 1)))

theorem pairClass_symm (h : Hist) (g : Hist → ℝ) (k l : ℕ) :
    pairClass h g k l=pairClass h g l k := by
  unfold pairClass
  rw [transfer_comm h k (k+1) l (l+1),transfer_comm h k (k+1) l (lower l 1),
    transfer_comm h k (lower k 1) l (l+1),transfer_comm h k (lower k 1) l (lower l 1)]
  ring

def signedPair (v : Vec n) (g : Hist → ℝ) (i j : Fin n) : ℝ :=
  (g (counts ((v+shift false i)+shift false j))+
   g (counts ((v+shift false i)-shift false j)))+
  (g (counts ((v-shift false i)+shift false j))+
   g (counts ((v-shift false i)-shift false j)))

theorem signedPair_exact (v : Vec n) (g : Hist → ℝ) (i j : Fin n) (hij : i≠j) :
    signedPair v g i j=pairClass (counts v) g (v i).natAbs (v j).natAbs := by
  have hpj : (v+shift false i) j=v j := by
    simp [shift,OddMoments.unit,Pi.add_apply,Ne.symm hij]
  have hmj : (v-shift false i) j=v j := by
    simp [shift,OddMoments.unit,Pi.sub_apply,Ne.symm hij]
  have hp := shift_counts_pair (v+shift false i) false j g
  have hm := shift_counts_pair (v-shift false i) false j g
  simp only [hpj,degree,Bool.false_eq_true,if_false] at hp
  simp only [hmj,degree,Bool.false_eq_true,if_false] at hm
  unfold signedPair
  rw [hp,hm]
  let F (h : Hist) := g (transfer h (v j).natAbs ((v j).natAbs+1))+
    g (transfer h (v j).natAbs (lower (v j).natAbs 1))
  have H := shift_counts_pair v false i F
  simpa only [F,degree,Bool.false_eq_true,if_false,pairClass] using H

-- This is the actual four-sign pair-shift sum, not a bound on hypothetical
-- multiplicities. The factor 2 accounts for unordered coordinate pairs.
theorem signed_pair_shift_sum (v : Vec n) (K : ℕ)
    (hk : ∀ i, (v i).natAbs≤K) (g : Hist → ℝ) :
    2*(∑ i : Fin n, ∑ j : Fin n, if i<j then signedPair v g i j else 0) =
      ∑ k ∈ Finset.range (K+1), ∑ l ∈ Finset.range (K+1),
        counts v k*(counts v l-indicator k l)*pairClass (counts v) g k l := by
  classical
  have htri : (∑ i : Fin n, ∑ j : Fin n, if i<j then signedPair v g i j else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i<j then pairClass (counts v) g (v i).natAbs (v j).natAbs else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i<j
    · simp only [if_pos h,signedPair_exact v g i j (ne_of_lt h)]
    · simp [h]
  rw [htri,triangular_twice _ (fun i j => pairClass_symm (counts v) g (v i).natAbs (v j).natAbs)]
  exact ordered_distinct_sum v K hk (pairClass (counts v) g)

end PathUAM.EvenShiftMultiplicity
#print axioms PathUAM.EvenShiftMultiplicity.ordered_distinct_sum
#print axioms PathUAM.EvenShiftMultiplicity.triangular_twice
#print axioms PathUAM.EvenShiftMultiplicity.single_shift_sum
#print axioms PathUAM.EvenShiftMultiplicity.pairClass_symm
#print axioms PathUAM.EvenShiftMultiplicity.signedPair_exact
#print axioms PathUAM.EvenShiftMultiplicity.signed_pair_shift_sum
