import PathUAM.PathEvenBudget

/-! DP III §5: the seven signed-relation cost polynomials and the exact
aggregation of their classified multiplicities. Coefficient extraction and
actual lattice counts remain separate inputs to weighted_cost_bound. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenEnvelope

-- Order: five, seven, eight, nine, ten ones; five twos; eight ones and a two.
def scaledCost (b : Bool) (n : ℝ) : Fin 7 → ℝ :=
  if b then ![3116253960*n^2+9348825600*n-28912200240,
    11178357120*n-8454176640,11178357120*n-8454176640,
    29264457600,29264457600,1016127000,14957389440]
  else ![549974040*n^2+4435175280*n-5961278400,
    1493946720*n+6828373440,11178357120*n-4552248960,
    5852891520,29264457600,1016127000,14957389440]

-- Combined (possibly redundant) bounds of DP III §4, including all signs.
def multiplicity (n : ℝ) : Fin 7 → ℝ :=
  ![2*n/5+2,2*n/7+2,22,14,2*(n/5)*(n/5-1)+16+14*n/5,2*n/5+2,30]

def envelope (b : Bool) (n : ℝ) (p : Fin 7) : ℝ :=
  scaledCost b n p / EvenBudget.den n

theorem scaledCost_nonneg (b : Bool) (n : ℝ) (hn : 35≤n) (p : Fin 7) :
    0≤scaledCost b n p := by
  fin_cases p <;> cases b <;> norm_num [scaledCost, Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
    nlinarith [sq_nonneg n]

theorem total_scaled (b : Bool) (n : ℝ) :
    (∑ p : Fin 7, multiplicity n p * scaledCost b n p)=EvenBudget.errNum b n := by
  cases b <;> norm_num [multiplicity,scaledCost,EvenBudget.errNum,Fin.sum_univ_succ,
    Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> ring

theorem envelope_nonneg (b : Bool) (n : ℝ) (hn : 35≤n) (p : Fin 7) :
    0≤envelope b n p := by
  unfold envelope
  apply div_nonneg (scaledCost_nonneg b n hn p)
  unfold EvenBudget.den
  positivity

theorem total_envelope (b : Bool) (n : ℝ) :
    (∑ p : Fin 7, multiplicity n p * envelope b n p)=EvenBudget.Berr b n := by
  simp only [envelope,← mul_div_assoc,← Finset.sum_div,total_scaled,EvenBudget.Berr]

/-- Sum all costs over a disjoint classification by the seven patterns.
The hypotheses are deliberately the actual per-pattern count and cost
obligations; neither is assumed to have been proved by this module. -/
theorem weighted_cost_bound {A : Type*} (R : Finset A) (classify : A → Fin 7)
    (cost : A → ℝ) (b : Bool) (n : ℝ) (hn : 35≤n)
    (hcount : ∀ p : Fin 7, ((R.filter (fun c => classify c=p)).card : ℝ) ≤ multiplicity n p)
    (hcost : ∀ c ∈ R, cost c ≤ envelope b n (classify c)) :
    (∑ c∈R, cost c) ≤ EvenBudget.Berr b n := by
  classical
  have hpart : (∑ c∈R, cost c) = ∑ p : Fin 7, ∑ c∈R.filter (fun c => classify c=p), cost c := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    simp
  rw [hpart,← total_envelope]
  apply Finset.sum_le_sum
  intro p _
  calc
    _ ≤ ∑ c∈R.filter (fun c => classify c=p), envelope b n p := by
      apply Finset.sum_le_sum
      intro c hc
      obtain ⟨hc,he⟩ := Finset.mem_filter.mp hc
      simpa only [he] using hcost c hc
    _ = ((R.filter (fun c => classify c=p)).card : ℝ) * envelope b n p := by
      simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hcount p) (envelope_nonneg b n hn p)

end PathUAM.EvenEnvelope
#print axioms PathUAM.EvenEnvelope.scaledCost_nonneg
#print axioms PathUAM.EvenEnvelope.total_scaled
#print axioms PathUAM.EvenEnvelope.envelope_nonneg
#print axioms PathUAM.EvenEnvelope.total_envelope
#print axioms PathUAM.EvenEnvelope.weighted_cost_bound
