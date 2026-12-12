import PathUAM.PathEvenFourier

/-! DP III §§3,5. Exact dimension-compressed recurrence for independent
Fourier coefficients. Every shift moves just one coordinate between magnitude
fibers. All arithmetic in the scaled recurrence is integral on genuine
histograms. Symbolic evaluation of particular words is a separate obligation. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenHistogramRead
open EvenFourier
variable {n : ℕ}

abbrev Hist := ℕ → ℝ

def indicator (k l : ℕ) : ℝ := if k=l then 1 else 0

def counts (v : Vec n) : Hist := fun k => ∑ i : Fin n, indicator (v i).natAbs k

def transfer (h : Hist) (k l : ℕ) : Hist := fun j => h j-indicator k j+indicator l j

def lower (k d : ℕ) : ℕ := ((k:ℤ)-(d:ℤ)).natAbs

theorem counts_zero_iff (v : Vec n) : counts v 0=(n:ℝ) ↔ v=0 := by
  classical
  constructor
  · intro h
    have hz : (∑ i : Fin n, (1-indicator (v i).natAbs 0))=0 := by
      simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul,mul_one]
      change (n:ℝ)-counts v 0=0
      rw [h,sub_self]
    funext i
    by_contra hi
    have hi' : v i≠0 := by simpa using hi
    have hp : (1-indicator (v i).natAbs 0) ≤ ∑ j : Fin n, (1-indicator (v j).natAbs 0) :=
      Finset.single_le_sum (f:=fun j : Fin n => 1-indicator (v j).natAbs 0)
        (fun j _ => by unfold indicator; split <;> norm_num) (Finset.mem_univ i)
    rw [hz] at hp
    have hn : (v i).natAbs≠0 := fun e => hi' (Int.natAbs_eq_zero.mp e)
    simp [indicator,hn] at hp
  · rintro rfl
    simp [counts,indicator]

theorem counts_transfer (u v : Vec n) (i : Fin n) (h : ∀ j, j≠i → u j=v j) :
    counts u = transfer (counts v) (v i).natAbs (u i).natAbs := by
  classical
  funext k
  have hu := Finset.sum_erase_add (Finset.univ : Finset (Fin n))
    (fun j => indicator (u j).natAbs k) (Finset.mem_univ i)
  have hv := Finset.sum_erase_add (Finset.univ : Finset (Fin n))
    (fun j => indicator (v j).natAbs k) (Finset.mem_univ i)
  have he : (∑ j ∈ Finset.univ.erase i, indicator (u j).natAbs k)=
      ∑ j ∈ Finset.univ.erase i, indicator (v j).natAbs k := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [h j (Finset.mem_erase.mp hj).1]
  change counts u k = counts v k-indicator (v i).natAbs k+indicator (u i).natAbs k
  change _ + _ = counts u k at hu
  change _ + _ = counts v k at hv
  linarith only [hu,hv,he]

private theorem shift_here (d : Bool) (i : Fin n) : shift d i i=(degree d:ℤ) := by
  cases d <;> norm_num [shift,degree,OddMoments.unit,Pi.add_apply]

private theorem shift_else (d : Bool) (i j : Fin n) (h : j≠i) : shift d i j=0 := by
  cases d <;> simp [shift,OddMoments.unit,Pi.add_apply,h]

private theorem abs_pair (z : ℤ) (d : ℕ) :
    ((z+(d:ℤ)).natAbs=z.natAbs+d ∧ (z-(d:ℤ)).natAbs=lower z.natAbs d) ∨
    ((z-(d:ℤ)).natAbs=z.natAbs+d ∧ (z+(d:ℤ)).natAbs=lower z.natAbs d) := by
  by_cases hz : 0≤z
  · left
    have he : (z.natAbs:ℤ)=z := Int.natAbs_of_nonneg hz
    constructor
    · have hp := Int.natAbs_of_nonneg (show 0≤z+(d:ℤ) by omega)
      omega
    · simp [lower,he]
  · right
    have he : (z.natAbs:ℤ) = -z := Int.ofNat_natAbs_of_nonpos (by omega)
    constructor
    · have hp := Int.ofNat_natAbs_of_nonpos (show z-(d:ℤ)≤0 by omega)
      omega
    · unfold lower
      rw [he,show z+(d:ℤ)=-(-z-(d:ℤ)) by ring,Int.natAbs_neg]

theorem shift_counts_pair (v : Vec n) (d : Bool) (i : Fin n) (f : Hist → ℝ) :
    f (counts (v+shift d i))+f (counts (v-shift d i)) =
      f (transfer (counts v) (v i).natAbs ((v i).natAbs+degree d))+
      f (transfer (counts v) (v i).natAbs (lower (v i).natAbs (degree d))) := by
  have hp := counts_transfer (v+shift d i) v i (by
    intro j hj; simp [Pi.add_apply,shift_else d i j hj])
  have hm := counts_transfer (v-shift d i) v i (by
    intro j hj; simp [Pi.sub_apply,shift_else d i j hj])
  rw [hp,hm]
  simp only [Pi.add_apply,Pi.sub_apply,shift_here]
  rcases abs_pair (v i) (degree d) with ⟨hp,hm⟩ | ⟨hm,hp⟩
  · rw [hp,hm]
  · rw [hp,hm,add_comm]

theorem group_counts (v : Vec n) (K : ℕ) (hk : ∀ i, (v i).natAbs≤K) (f : ℕ → ℝ) :
    (∑ i : Fin n, f (v i).natAbs) = ∑ k ∈ Finset.range (K+1), counts v k*f k := by
  classical
  unfold counts
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  symm
  rw [Finset.sum_eq_single (v i).natAbs]
  · simp [indicator]
  · intro k _ hne; simp [indicator,Ne.symm hne]
  · intro h; exact False.elim (h (Finset.mem_range.mpr (by have hh:=hk i; omega)))

def scaledRead (n : ℕ) (b : Bool) : List Bool → ℕ → Hist → ℝ
  | [],_,h => if h 0=(n:ℝ) then 1 else 0
  | d::ds,K,h =>
      2*offset b d*scaledRead n b ds (K+degree d) h +
      ∑ k ∈ Finset.range (K+1), h k *
        (scaledRead n b ds (K+degree d) (transfer h k (k+degree d))+
         scaledRead n b ds (K+degree d) (transfer h k (lower k (degree d))))

private theorem shift_bound (v : Vec n) (K : ℕ) (hk : ∀ i, (v i).natAbs≤K)
    (d : Bool) (i j : Fin n) :
    ((v+shift d i) j).natAbs≤K+degree d ∧ ((v-shift d i) j).natAbs≤K+degree d := by
  have hs : (shift d i j).natAbs≤degree d := by
    by_cases h : j=i
    · subst j; rw [shift_here]; simp
    · rw [shift_else d i j h]; simp
  exact ⟨(Int.natAbs_add_le _ _).trans (Nat.add_le_add (hk j) hs),
    (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (hk j) hs)⟩

-- This theorem connects the symbolic compressed recurrence to the actual
-- cosine read, rather than postulating a polynomial identity for samples.
theorem scaledRead_exact (b : Bool) (ds : List Bool) (v : Vec n) (K : ℕ)
    (hk : ∀ i, (v i).natAbs≤K) :
    scaledRead n b ds K (counts v)=(2:ℝ)^ds.length * read b freeHit ds v := by
  induction ds generalizing v K with
  | nil => simp [scaledRead,read,freeHit,counts_zero_iff]
  | cons d ds ih =>
    let L := K+degree d
    let f : Hist → ℝ := scaledRead n b ds L
    have h0 : f (counts v)=(2:ℝ)^ds.length*read b freeHit ds v :=
      ih v L (fun i => (hk i).trans (Nat.le_add_right K (degree d)))
    have hp (i : Fin n) : f (counts (v+shift d i))=
        (2:ℝ)^ds.length*read b freeHit ds (v+shift d i) :=
      ih _ L (fun j => (shift_bound v K hk d i j).1)
    have hm (i : Fin n) : f (counts (v-shift d i))=
        (2:ℝ)^ds.length*read b freeHit ds (v-shift d i) :=
      ih _ L (fun j => (shift_bound v K hk d i j).2)
    have hs : (∑ k ∈ Finset.range (K+1), counts v k*
        (f (transfer (counts v) k (k+degree d))+f (transfer (counts v) k (lower k (degree d))))) =
        ∑ i : Fin n, (f (counts (v+shift d i))+f (counts (v-shift d i))) := by
      rw [← group_counts v K hk]
      apply Finset.sum_congr rfl
      intro i _
      exact (shift_counts_pair v d i f).symm
    change 2*offset b d*f (counts v)+_ = _
    rw [hs,h0]
    simp_rw [hp,hm,← mul_add,← Finset.mul_sum]
    simp only [List.length_cons,pow_succ,read,← Finset.mul_sum]
    ring

-- The four scaled amplitudes are the coefficients in 2*n² times the
-- unsquared physical density when each word factor is itself scaled by 2.
def intAmplitude (n : ℕ) : Fin 4 → ℝ :=
  ![20000*(n:ℝ)^2,-3707*(n:ℝ),127,-1336*(n:ℝ)]

theorem intAmplitude_exact (n : ℕ) (hn : 0<n) (i : Fin 4) :
    intAmplitude n i * (2:ℝ)^(termWord i).length = 2*(n:ℝ)^2*amplitude n i := by
  have hn' : (n:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hn
  fin_cases i <;> norm_num [intAmplitude,termWord,amplitude,Matrix.cons_val_zero,Matrix.cons_val_succ] <;>
    field_simp [hn'] <;> ring

def numerator (n : ℕ) (b : Bool) (K : ℕ) (h : Hist) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, intAmplitude n i*intAmplitude n j*
    scaledRead n b (termWord i++termWord j) K h

theorem numerator_exact (b : Bool) (v : Vec n) (K : ℕ) (hn : 0<n)
    (hk : ∀ i, (v i).natAbs≤K) :
    numerator n b K (counts v)=EvenBudget.den (n:ℝ)*trialRead b freeHit v := by
  unfold numerator trialRead
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [scaledRead_exact b _ v K hk,List.length_append,pow_add]
  calc
    _ = (intAmplitude n i*2^(termWord i).length)*(intAmplitude n j*2^(termWord j).length)*
      read b freeHit (termWord i++termWord j) v := by ring
    _ = _ := by rw [intAmplitude_exact n hn i,intAmplitude_exact n hn j]; unfold EvenBudget.den; ring

end PathUAM.EvenHistogramRead
#print axioms PathUAM.EvenHistogramRead.counts_zero_iff
#print axioms PathUAM.EvenHistogramRead.counts_transfer
#print axioms PathUAM.EvenHistogramRead.shift_counts_pair
#print axioms PathUAM.EvenHistogramRead.group_counts
#print axioms PathUAM.EvenHistogramRead.scaledRead_exact
#print axioms PathUAM.EvenHistogramRead.intAmplitude_exact
#print axioms PathUAM.EvenHistogramRead.numerator_exact
