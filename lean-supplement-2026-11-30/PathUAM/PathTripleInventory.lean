import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Lean.Elab.Tactic.Omega

/-! DP Part II §4: arithmetic reduction of the central 3r array, after
cyclotomic localization, t=+1 normalization, and reduction of the outside
contribution to one signed triple. The localization itself is not proved here. -/
namespace PathUAM.TripleInventory

set_option maxHeartbeats 4000000

/-- Column cost bounds valid for every integer t,d. -/
theorem column_lower (t d : ℤ) : |t| ≤ |d| + 2 * |t + d| := by
  have h := abs_sub (t+d) d
  have h0 := abs_nonneg (t+d)
  rw [show t + d - d = t by ring] at h
  linarith

/-- Once t=1 and the cost is at most five, there are just four column values. -/
theorem column_choices (d : ℤ) (h : |d| + 2 * |1+d| ≤ 5) :
    d = -2 ∨ d = -1 ∨ d = 0 ∨ d = 1 := by
  have h1 := le_abs_self d
  have h2 := neg_le_abs d
  have h3 := le_abs_self (1+d)
  have h4 := neg_le_abs (1+d)
  omega

/-- Exceptional counts a,b,c correspond to d=-2,0,1 respectively.
    The remaining R-a-b-c columns have d=-1. Outside sign s=0,±1. -/
def centralLength (R a b c : ℤ) : ℤ := R + 1 + 3*a + b + 4*c

def centralCharge (R a b c : ℤ) : ℤ := 1 - R - 3*a + 3*b + 6*c

def totalLength (R a b c s : ℤ) : ℤ := centralLength R a b c + (if s = 0 then 0 else 3)

def totalCharge (R a b c s : ℤ) : ℤ := centralCharge R a b c + 3*s

/-- Five count rows in DP II §4. Permutations are accounted for separately. -/
def Table (R a b c s : ℤ) : Prop :=
  (R = 5 ∧ a = 0 ∧ b = 2 ∧ c = 0 ∧ s = 0) ∨
  (R = 5 ∧ a = 0 ∧ b = 0 ∧ c = 1 ∧ s = 0) ∨
  (R = 5 ∧ a = 0 ∧ b = 1 ∧ c = 0 ∧ s = 1) ∨
  (R = 6 ∧ a = 0 ∧ b = 1 ∧ c = 0 ∧ s = 0) ∨
  (R = 6 ∧ a = 0 ∧ b = 0 ∧ c = 0 ∧ s = 1)

/-- Exhaustiveness and converse for the count-level table. This ranges over
    arbitrary integer counts, not a numerical scan of moduli q. -/
theorem table_iff (R a b c s : ℤ)
    (hR : R = 5 ∨ R = 6 ∨ R = 8 ∨ R = 9)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hcount : a+b+c ≤ R)
    (hs : s = -1 ∨ s = 0 ∨ s = 1) :
    (totalLength R a b c s ≤ 10 ∧ totalLength R a b c s % 2 = 0 ∧
      (totalCharge R a b c s = -2 ∨ totalCharge R a b c s = 0 ∨
       totalCharge R a b c s = 2)) ↔ Table R a b c s := by
  rcases hR with hR | hR | hR | hR <;>
    rcases hs with hs | hs | hs <;>
    subst R <;> subst s <;>
    simp [totalLength, totalCharge, centralLength, centralCharge, Table] <;> omega

/-- Every extra count row has nonzero charge; the last two conductors cannot
    occur in this reduced table. -/
theorem table_consequences (R a b c s : ℤ) (h : Table R a b c s) :
    (R = 5 ∨ R = 6) ∧ (totalCharge R a b c s = -2 ∨ totalCharge R a b c s = 2) := by
  unfold Table at h
  rcases h with h | h | h | h | h <;>
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩ <;>
    norm_num [totalCharge, centralCharge]

#print axioms column_lower
#print axioms column_choices
#print axioms table_iff
#print axioms table_consequences

end PathUAM.TripleInventory
