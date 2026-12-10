import PathUAM.PathZZZZZZZZZZZZZOddSupport

/-! Exact scalar bounds and aggregation of the six relation types of DP I.
No relation classification is assumed proved by these scalar inequalities. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.OddCostBounds
open OddMoments GeneralOddBudget OddSupport

/-- Total per-relation cost bound in the absence of the conductor 35. -/
def non35 (n : ℝ) : ℝ := 56448/n^2 + 1451520/n^3 + 4233600/n^4

/-- Total per-relation cost bound allowing the conductor 35. -/
def allTypes (n : ℝ) : ℝ := 56448/n^2 + 11007360/n^3 + 4572288/n^4

theorem non35_lt (n : ℝ) (hn : 27 ≤ n) : non35 n < 160 := by
  have hp : 0 < n := by linarith
  have h0 := Positivity.odd0_non35_error_num n hn
  have he : non35 n = (56448*n^2+1451520*n+4233600)/n^4 := by
    unfold non35
    field_simp [ne_of_gt hp] <;> ring
  rw [he]
  apply (div_lt_iff₀ (pow_pos hp 4)).2
  linarith

theorem allTypes_lt (n : ℝ) (hn : 87 ≤ n) : allTypes n < 25 := by
  have hp : 0 < n := by linarith
  have h0 := Positivity.odd0_mult35_error_num n hn
  have he : allTypes n = (56448*n^2+11007360*n+4572288)/n^4 := by
    unfold allTypes
    field_simp [ne_of_gt hp] <;> ring
  rw [he]
  apply (div_lt_iff₀ (pow_pos hp 4)).2
  linarith

theorem pure5_le (n : ℝ) (hn : 12 ≤ n) : 56448/n^2 ≤ 392 := by
  have hp : 0 < n := by linarith
  apply (div_le_iff₀ (pow_pos hp 2)).2
  have hh : 144 ≤ n^2 := by nlinarith [sq_nonneg (n-12)]
  linarith

/-- Aggregating the six class bounds gives exactly the manuscript's constants.
The arguments are the six nonnegative sums, not the individual relations. -/
theorem aggregate_six (n a b c d e f : ℝ)
    (ha : a ≤ 56448/n^2) (hb : b ≤ 1451520/n^3)
    (hc : c ≤ 4233600/n^4) (hd : d ≤ 846720/n^3)
    (he : e ≤ 8709120/n^3) (hf : f ≤ 338688/n^4) :
    a+b+c+d+e+f ≤ allTypes n := by
  unfold allTypes
  have h : (1451520:ℝ)/n^3+846720/n^3+8709120/n^3 = 11007360/n^3 := by ring
  have h' : (4233600:ℝ)/n^4+338688/n^4 = 4572288/n^4 := by ring
  linarith

theorem aggregate_three (n a b c : ℝ)
    (ha : a ≤ 56448/n^2) (hb : b ≤ 1451520/n^3) (hc : c ≤ 4233600/n^4) :
    a+b+c ≤ non35 n := by unfold non35; linarith

/-- If a certified inventory satisfies the Part I bounds, its correction cost
is strictly below the available slack. The premises remain explicit. -/
theorem uniform_of_cases (m : ℕ) (hm : 3 ≤ m) (h3 : ¬ 3 ∣ 2*m+1)
    (S : Finset (Vec m))
    (hS : ∀ v : Vec m, weight v ≤ 10 → (Phase.freq (energy m) v=0 ↔ v ∈ S))
    (hcase : let E := ∑ c ∈ (S.erase 0).filter Relevant, relationCost m c
      (27 ≤ m ∧ E ≤ non35 m) ∨ (87 ≤ m ∧ E ≤ allTypes m) ∨
      (12 ≤ m ∧ E ≤ 56448/(m:ℝ)^2) ∨ E ≤ 0) :
    Walk.UniformAverageMixing (2*m) := by
  apply uniform_of_relevant_cost m hm h3 S hS
  dsimp only at hcase
  rcases hcase with h|h|h|h
  · have hn : (27:ℝ) ≤ m := by exact_mod_cast h.1
    have hb := non35_lt m hn
    linarith [h.2]
  · have hn : (87:ℝ) ≤ m := by exact_mod_cast h.1
    have hb := allTypes_lt m hn
    linarith [h.2]
  · have hn : (12:ℝ) ≤ m := by exact_mod_cast h.1
    have hb := pure5_le m hn
    linarith [h.2]
  · linarith

end PathUAM.OddCostBounds
#print axioms PathUAM.OddCostBounds.non35_lt
#print axioms PathUAM.OddCostBounds.allTypes_lt
#print axioms PathUAM.OddCostBounds.pure5_le
#print axioms PathUAM.OddCostBounds.aggregate_six
#print axioms PathUAM.OddCostBounds.aggregate_three
#print axioms PathUAM.OddCostBounds.uniform_of_cases
