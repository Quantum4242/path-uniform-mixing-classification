import PathUAM.PathEvenFiniteGap
import PathUAM.PathEvenGlobalBudget

/-! DP III §6. The existing signed cost grouping is an equality at every
positive dimension, not just the dimension-35 envelope. For small
exceptional sectors use the exact pattern costs and certified counts
where that sharper triangle bound suffices. Retain the signed finiteGap
route for the other three sectors. Candidate source. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenSmallBudget
open EvenFourier EvenGlobalBudget EvenEnvelopeBridge
open EvenCostGrouping EvenPolynomialRead EvenReadCertificate

variable {n : ℕ}
def patternCost (n : ℕ) (b : Bool) (p : Fin 7) : ℝ :=
  groupedP n b (patternBound p) (asHist (patternDeviation p)) /
    (2*EvenBudget.den (n:ℝ))

theorem patternCost_exact (b : Bool) (c : Vec n) (p : Fin 7)
    (hn : 0<n) (hc : Pattern c p) :
    EvenSignedCost.fullCost b c=patternCost n b p := by
  have h := scaled_fullCost_polynomial b c (patternBound p) hn hc.1
  rw [deviation_of_pattern c p hc] at h
  have hd : 0<EvenBudget.den (n:ℝ) := by unfold EvenBudget.den; positivity
  unfold patternCost
  apply (eq_div_iff (show 2*EvenBudget.den (n:ℝ)≠0 by positivity)).2
  nlinarith only [h]

/-- The exact full signed cost summed over pattern fibers. No loss from
replacing individual shifts with a universal coefficient estimate. -/
theorem error_le_pattern_counts (a : Fin n → ℝ) (b : Bool) (hn : 0<n)
    (classify : Vec n → Fin 7) (C : Fin 7 → ℕ)
    (hpattern : ∀ c ∈ (relations a).erase 0, Pattern c (classify c))
    (hcount : ∀ p : Fin 7, (((relations a).erase 0).filter
      (fun c => classify c=p)).card=C p) :
    error a b≤∑ p : Fin 7,(C p:ℝ)*patternCost n b p := by
  classical
  let R := (relations a).erase 0
  calc
    error a b ≤ ∑ c∈R,EvenSignedCost.fullCost b c := error_le_sum a b hn
    _ = ∑ c∈R,patternCost n b (classify c) := by
      apply Finset.sum_congr rfl
      intro c hc
      exact patternCost_exact b c _ hn (hpattern c hc)
    _ = ∑ c∈R,∑ p : Fin 7, if classify c=p then patternCost n b p else 0 := by
      apply Finset.sum_congr rfl
      intro c _
      symm
      rw [Finset.sum_eq_single (classify c)]
      · simp
      · intro p _ hp
        simp [Ne.symm hp]
      · simp
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const,nsmul_eq_mul]
      rw [hcount p]

/-- Use the actual correction gap, without the dimension-35 universal
envelope or the fixed 14500000 slack. -/
theorem exact_gap_of_pattern_counts (a : Fin n → ℝ) (b : Bool) (N : ℝ)
    (hn : 0<n) (hN : 0<N)
    (classify : Vec n → Fin 7) (C : Fin 7 → ℕ)
    (hpattern : ∀ c ∈ (relations a).erase 0, Pattern c (classify c))
    (hcount : ∀ p : Fin 7, (((relations a).erase 0).filter
      (fun c => classify c=p)).card=C p)
    (hslack : (∑ p : Fin 7,(C p:ℝ)*patternCost n b p) <
      EvenCorrection.normalizer b n N-EvenBudget.Z b n-
        2*n*(|EvenBudget.U b n-EvenBudget.D b n|+
          |EvenBudget.bias b*EvenBudget.U b n-EvenBudget.W b n|)) :
    2*∑ x : EvenCorrection.Mark n,
      |EvenCorrection.normalizer b n N*EvenCorrection.target b n N x-
        expectation a (trial a b*mode a (EvenMarks.code x))|
      < EvenCorrection.normalizer b n N-expectation a (trial a b) := by
  have h := error_le_pattern_counts a b hn classify C hpattern hcount
  exact EvenCorrection.correction_gap b n N hN (expectation a) (trial a b)
    (fun x => mode a (EvenMarks.code x)) _ h hslack

end PathUAM.EvenSmallBudget
#print axioms PathUAM.EvenSmallBudget.patternCost_exact
#print axioms PathUAM.EvenSmallBudget.error_le_pattern_counts
#print axioms PathUAM.EvenSmallBudget.exact_gap_of_pattern_counts
