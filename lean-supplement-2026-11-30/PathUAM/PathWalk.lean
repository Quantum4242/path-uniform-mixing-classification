import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

noncomputable section
open MeasureTheory
open scoped BigOperators NNReal ENNReal Classical

namespace PathUAM.Walk

def adjacency (N : ℕ) := (SimpleGraph.pathGraph N).adjMatrix ℂ

def evolution (N : ℕ) (t : ℝ) :=
  NormedSpace.exp (((t : ℂ) * Complex.I) • adjacency N)

def mixing (N : ℕ) (t : ℝ) (i j : Fin N) : ℝ := Complex.normSq (evolution N t i j)

/-- One Borel law on the real line is shared by all initial and final sites. -/
def UniformAverageMixing (N : ℕ) : Prop :=
  ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
    ∀ i j : Fin N, ∫ t, mixing N t i j ∂μ = 1 / (N : ℝ)

/-- Exact finite mixtures at actual times induce a Borel readout law. -/
theorem of_finite_readout (N k : ℕ) (t : Fin k → ℝ) (w : Fin k → ℝ≥0)
    (mass : ∑ a, w a = 1)
    (target : ∀ i j, ∑ a, (w a : ℝ) * mixing N (t a) i j = 1 / (N : ℝ)) :
    UniformAverageMixing N := by
  let μ : Measure ℝ := Measure.sum (fun a => (w a : ℝ≥0∞) • Measure.dirac (t a))
  refine ⟨μ, ⟨?_⟩, ?_⟩
  · simp [μ, ← ENNReal.ofNNReal_finsetSum, mass]
  · intro i j
    change (∫ x, mixing N x i j ∂Measure.sum _) = _
    rw [integral_sum_dirac (fun a => (ENNReal.coe_ne_top : (w a : ℝ≥0∞) ≠ ∞)), tsum_fintype]
    exact target i j

theorem mixing_symmetric (N : ℕ) (t : ℝ) (i j : Fin N) :
    mixing N t i j = mixing N t j i := by
  have h : (adjacency N).IsSymm := (SimpleGraph.pathGraph N).isSymm_adjMatrix
  have he := (h.smul ((t : ℂ)*Complex.I)).exp
  exact congrArg Complex.normSq (he.apply j i)

private def H : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, -1]

private def hadamard : (Matrix (Fin 2) (Fin 2) ℂ)ˣ where
  val := H
  inv := (2 : ℂ)⁻¹ • H
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [H, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [H, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

/-- Exact transfer on the two-site path at the nonnegative time π/2. -/
theorem two_site_transfer : evolution 2 (Real.pi/2) = Complex.I • adjacency 2 := by
  let z : ℂ := (Real.pi : ℂ)/2 * Complex.I
  let D := Matrix.diagonal (![z, -z] : Fin 2 → ℂ)
  have diag : ((((Real.pi/2 : ℝ) : ℂ) * Complex.I) • adjacency 2) =
      (hadamard : Matrix (Fin 2) (Fin 2) ℂ) * D * (↑(hadamard⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two] <;> simp [hadamard,H,D,z,Matrix.diagonal,
        adjacency,SimpleGraph.adjMatrix_apply,SimpleGraph.pathGraph_adj] <;> ring
  unfold evolution
  rw [diag, Matrix.exp_units_conj, Matrix.exp_diagonal]
  have ep : NormedSpace.exp z = Complex.I := by
    rw [← Complex.exp_eq_exp_ℂ]; exact Complex.exp_pi_div_two_mul_I
  have en : NormedSpace.exp (-z) = -Complex.I := by
    rw [← Complex.exp_eq_exp_ℂ]
    simpa [z, neg_div, neg_mul] using Complex.exp_neg_pi_div_two_mul_I
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two] <;> simp [hadamard,H,Matrix.diagonal,
      ep,en,adjacency,SimpleGraph.adjMatrix_apply,SimpleGraph.pathGraph_adj] <;> ring

/-- The equal mixture of times 0 and π/2 gives the physical instance q=3. -/
theorem uniform_two_sites : UniformAverageMixing 2 := by
  apply of_finite_readout 2 2 ![0,Real.pi/2] (fun _ => 1/2)
  · norm_num [Fin.sum_univ_two]
  intro i j
  have ez : evolution 2 0 = 1 := by simp [evolution]
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_two, mixing, ez, two_site_transfer, adjacency, Matrix.one_apply,
      SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj]

#print axioms two_site_transfer
#print axioms uniform_two_sites
end PathUAM.Walk
#print axioms PathUAM.Walk.of_finite_readout
#print axioms PathUAM.Walk.mixing_symmetric




