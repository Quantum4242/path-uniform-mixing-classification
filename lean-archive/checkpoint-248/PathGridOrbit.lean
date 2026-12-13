import PathUAM.PathGridArithmetic
import PathUAM.PathTimeReadout
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-! Nonnegative time indices and translations of an algebraic grid.
The remaining character separation argument must supply dense_zpow. -/
noncomputable section
namespace PathUAM.GridOrbit
open Set

theorem flow_add {m : ℕ} (a : Fin m → ℝ) (t s : ℝ) :
    Phase.flow a (t+s) = Phase.flow a t * Phase.flow a s := by
  apply Subtype.ext
  funext i
  change Circle.exp ((t+s)*a i) = Circle.exp (t*a i) * Circle.exp (s*a i)
  rw [add_mul, Circle.exp_add]

theorem flow_zpow {m : ℕ} (a : Fin m → ℝ) (δ : ℝ) (j : ℤ) :
    Phase.flow a (δ*(j:ℝ)) = Phase.flow a δ ^ j := by
  apply Subtype.ext
  funext i
  change Circle.exp ((δ*(j:ℝ))*a i) = Circle.exp (δ*a i) ^ j
  rw [← Circle.exp_intCast_mul]
  congr 1
  ring

theorem flow_pow {m : ℕ} (a : Fin m → ℝ) (δ : ℝ) (j : ℕ) :
    Phase.flow a (δ*(j:ℝ)) = Phase.flow a δ ^ j := by
  apply Subtype.ext
  funext i
  change Circle.exp ((δ*(j:ℝ))*a i) = Circle.exp (δ*a i) ^ j
  rw [← Circle.exp_natCast_mul]
  congr 1
  ring

theorem dense_grid_of_dense_zpow {m : ℕ} (a : Fin m → ℝ) (t0 δ : ℝ)
    (hd : DenseRange (fun j : ℤ => Phase.flow a δ ^ j)) :
    DenseRange (fun j : ℕ => Phase.flow a (t0+δ*j)) := by
  have hn : DenseRange (fun j : ℕ => Phase.flow a δ ^ j) :=
    denseRange_zpow_iff_pow.mp hd
  have hs : Function.Surjective (fun z : Phase.group a => Phase.flow a t0 * z) := by
    intro z
    refine ⟨(Phase.flow a t0)⁻¹*z, ?_⟩
    simp [← mul_assoc]
  have ht := hs.denseRange.comp hn
    (continuous_const.mul continuous_id)
  simpa only [Function.comp_def, ← flow_pow, ← flow_add] using ht

end PathUAM.GridOrbit
#print axioms PathUAM.GridOrbit.flow_add
#print axioms PathUAM.GridOrbit.flow_zpow
#print axioms PathUAM.GridOrbit.flow_pow
#print axioms PathUAM.GridOrbit.dense_grid_of_dense_zpow
