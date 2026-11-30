import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-! DP Part II §6, square-completion rescue of q=33.
The exact moment values and error estimate remain external hypotheses.
The square identity and conditional strict floor are the scope here. -/
namespace PathUAM.Q33
open scoped BigOperators

theorem square_lower (a b x y u v : ℝ) (ha : 0 < a)
    (huv : u^2 + v^2 = 1) :
    -(3*a + b^2/a) ≤ a*(x^2+y^2-3) + 2*b*(x*u+y*v) := by
  have he : a*(x^2+y^2-3) + 2*b*(x*u+y*v) =
      a*((x+(b/a)*u)^2+(y+(b/a)*v)^2) - 3*a - (b^2/a)*(u^2+v^2) := by
    field_simp [ne_of_gt ha] <;> ring
  rw [huv, mul_one] at he
  have hp : 0 ≤ a*((x+(b/a)*u)^2+(y+(b/a)*v)^2) := by positivity
  linarith

noncomputable def A : ℝ := 42107 / 4096
noncomputable def B : ℝ := 40931 / 4096
noncomputable def G : ℝ := 3573329 / 4096
noncomputable def extra : ℝ := 862785 / 2048

theorem exact_margin : G - 5*(3*A + B^2/A) - extra = 42831862673 / 172470272 := by
  norm_num [A, B, G, extra]

/-- Conditional lower floor for the five triple corrections, with F ≥ 0 and
    the additional correction bounded below by -extra. -/
theorem density_floor (x y : Fin 5 → ℝ) (u v F C : ℝ)
    (huv : u^2+v^2 = 1) (hF : 0 ≤ F) (hC : -extra ≤ C) :
    (42831862673 : ℝ) / 172470272 ≤ F + G + C +
      ∑ j, (A*(x j^2+y j^2-3) + 2*B*(x j*u+y j*v)) := by
  have ha : 0 < A := by norm_num [A]
  have hs : (∑ _j : Fin 5, -(3*A+B^2/A)) ≤
      ∑ j, (A*(x j^2+y j^2-3) + 2*B*(x j*u+y j*v)) :=
    Finset.sum_le_sum (fun j _ => square_lower A B (x j) (y j) u v ha huv)
  have hconst : (∑ _j : Fin 5, -(3*A+B^2/A)) = -5*(3*A+B^2/A) := by
    simp <;> ring
  rw [hconst] at hs
  rw [← exact_margin]
  linarith

#print axioms square_lower
#print axioms exact_margin
#print axioms density_floor

end PathUAM.Q33
