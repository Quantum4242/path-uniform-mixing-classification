import PathUAM.PathEvenFourier

/-! Part III §5: the cost of one short relation uses both signs of each
mark. Doubling a single representative is valid only after pairing c and -c. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenSignedCost
open EvenFourier EvenCorrection
variable {n : ℕ}

theorem read_neg (b : Bool) (test : Vec n → ℝ)
    (ht : ∀ v, test (-v) = test v) (ds : List Bool) (v : Vec n) :
    read b test ds (-v) = read b test ds v := by
  induction ds generalizing v with
  | nil => exact ht v
  | cons d ds ih =>
    simp only [read, ih v]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show -v + shift d i = -(v-shift d i) by abel,
      show -v - shift d i = -(v+shift d i) by abel]
    simp only [ih]
    rw [add_comm]

theorem trialRead_neg (b : Bool) (test : Vec n → ℝ)
    (ht : ∀ v, test (-v) = test v) (v : Vec n) :
    trialRead b test (-v) = trialRead b test v := by
  simp only [trialRead, read_neg b test ht]

theorem hit_neg (a : Fin n → ℝ) (v : Vec n) : hit a (-v) = hit a v := by
  simp [hit, Phase.freq, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]

theorem freeHit_neg (v : Vec n) : freeHit (-v) = freeHit v := by
  simp [freeHit]

/-- The paper's single-relation cost, with both signs of every mark. -/
def fullCost (b : Bool) (c : Vec n) : ℝ :=
  |trialRead b freeHit (0-c)| +
    ∑ x : Mark n, (|trialRead b freeHit (EvenMarks.code x-c)| +
      |trialRead b freeHit (-EvenMarks.code x-c)|)

/-- Exact equality for a sign-paired relation, not for either member alone. -/
theorem fullCost_pair (b : Bool) (c : Vec n) :
    2*fullCost b c = relationCost b c + relationCost b (-c) := by
  have hz : (0 : Vec n)-(-c) = -(0-c) := by abel
  have hx (x : Mark n) : EvenMarks.code x-(-c) = -(-EvenMarks.code x-c) := by abel
  simp only [fullCost, relationCost, hz, hx, trialRead_neg b freeHit freeHit_neg,
    Finset.sum_add_distrib]
  ring

/-- Both signs have the same actual and independent moments. Applying
both triangle inequalities gives precisely the full signed cost. -/
theorem total_error_signed (a : Fin n → ℝ) (b : Bool) (R : Finset (Vec n))
    (hR : ∀ u : Vec n, OddMoments.weight u≤10 → (Phase.freq a u=0 ↔ u∈R)) :
    |trialRead b (hit a) 0-trialRead b freeHit 0| +
      2*∑ x : Mark n, |trialRead b (hit a) (EvenMarks.code x)-trialRead b freeHit (EvenMarks.code x)| ≤
      ∑ c∈R.erase 0, fullCost b c := by
  classical
  have h0 : (0 : Vec n) ∈ R := (hR 0 (by simp [OddMoments.weight])).mp (by simp [Phase.freq])
  have he (v : Vec n) (hv : OddMoments.weight v≤2) :
      trialRead b (hit a) v-trialRead b freeHit v =
        ∑ c∈R.erase 0, trialRead b freeHit (v-c) := by
    rw [trial_relation_sum a b R hR v hv,
      ← Finset.sum_erase_add R (fun c => trialRead b freeHit (v-c)) h0]
    simp
  have ht (v : Vec n) (hv : OddMoments.weight v≤2) :
      |trialRead b (hit a) v-trialRead b freeHit v| ≤
        ∑ c∈R.erase 0, |trialRead b freeHit (v-c)| := by
    rw [he v hv]
    exact Finset.abs_sum_le_sum_abs _ _
  have hz := ht 0 (by simp [OddMoments.weight])
  have hx : (∑ x : Mark n, 2*|trialRead b (hit a) (EvenMarks.code x)-
      trialRead b freeHit (EvenMarks.code x)|) ≤
      ∑ x : Mark n, ((∑ c∈R.erase 0, |trialRead b freeHit (EvenMarks.code x-c)|) +
        ∑ c∈R.erase 0, |trialRead b freeHit (-EvenMarks.code x-c)|) := by
    apply Finset.sum_le_sum
    intro x _
    have hp := ht (EvenMarks.code x) (EvenMarks.code_weight x)
    have hw : OddMoments.weight (-EvenMarks.code x)≤2 := by
      simpa [OddMoments.weight] using EvenMarks.code_weight x
    have hm := ht (-EvenMarks.code x) hw
    rw [trialRead_neg b (hit a) (hit_neg a), trialRead_neg b freeHit freeHit_neg] at hm
    linarith only [hp,hm]
  rw [← Finset.mul_sum] at hx
  calc
    _ ≤ (∑ c∈R.erase 0, |trialRead b freeHit (0-c)|) +
        ∑ x : Mark n, ((∑ c∈R.erase 0, |trialRead b freeHit (EvenMarks.code x-c)|) +
          ∑ c∈R.erase 0, |trialRead b freeHit (-EvenMarks.code x-c)|) := by
      linarith only [hz,hx]
    _ = _ := by
      have hp : (∑ x : Mark n, ∑ c∈R.erase 0, |trialRead b freeHit (EvenMarks.code x-c)|) =
          ∑ c∈R.erase 0, ∑ x : Mark n, |trialRead b freeHit (EvenMarks.code x-c)| := Finset.sum_comm
      have hm : (∑ x : Mark n, ∑ c∈R.erase 0, |trialRead b freeHit (-EvenMarks.code x-c)|) =
          ∑ c∈R.erase 0, ∑ x : Mark n, |trialRead b freeHit (-EvenMarks.code x-c)| := Finset.sum_comm
      simp only [fullCost, Finset.sum_add_distrib]
      rw [hp,hm]
      ring

theorem haar_error_signed (a : Fin n → ℝ) (b : Bool) (R : Finset (Vec n))
    (hR : ∀ u : Vec n, OddMoments.weight u≤10 → (Phase.freq a u=0 ↔ u∈R)) :
    |expectation a (trial a b)-trialRead b freeHit (0 : Vec n)|+
      2*∑ x : Mark n, |expectation a (trial a b * mode a (EvenMarks.code x))-
        trialRead b freeHit (EvenMarks.code x)| ≤ ∑ c∈R.erase 0, fullCost b c := by
  have hm := exact_trial_moment a b (0 : Vec n)
  rw [mode_zero,mul_one] at hm
  simp only [hm,exact_trial_moment]
  exact total_error_signed a b R hR

end PathUAM.EvenSignedCost
#print axioms PathUAM.EvenSignedCost.read_neg
#print axioms PathUAM.EvenSignedCost.trialRead_neg
#print axioms PathUAM.EvenSignedCost.hit_neg
#print axioms PathUAM.EvenSignedCost.freeHit_neg
#print axioms PathUAM.EvenSignedCost.fullCost_pair
#print axioms PathUAM.EvenSignedCost.total_error_signed
#print axioms PathUAM.EvenSignedCost.haar_error_signed
