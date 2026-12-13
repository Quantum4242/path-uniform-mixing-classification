import PathUAM.PathGridFiniteEven
import PathUAM.PathEvenFiniteGapCases1

/-! Prescribed-grid readouts of the original finite exception certificates. -/
noncomputable section
namespace PathUAM.GridPathReadout.FiniteEven

theorem q40_grid (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ ≠ 0) :
    UniformGridMixing 39 (19*(19+1)+1) t0 δ := by
  apply even_uniform_grid_of_finite_relations 19 (by decide) (by decide)
    PathUAM.EvenFiniteInteger.Certificates.q40.R t0 δ hδ hd
  · intro s u hw
    cases s
    · exact PathUAM.EvenFinitePrune.Concrete.q40_b1.complete_list u hw
    · exact PathUAM.EvenFinitePrune.Concrete.q40_b0.complete_list u hw
  · intro s
    cases s
    · exact PathUAM.EvenFiniteInteger.Certificates.q40_b1.positive_gap
    · exact PathUAM.EvenFiniteInteger.Certificates.q40_b0.positive_gap

theorem q50_grid (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ ≠ 0) :
    UniformGridMixing 49 (24*(24+1)+1) t0 δ := by
  apply even_uniform_grid_of_finite_relations 24 (by decide) (by decide)
    PathUAM.EvenFiniteInteger.Certificates.q50.R t0 δ hδ hd
  · intro s u hw
    cases s
    · exact PathUAM.EvenFinitePrune.Concrete.q50_b0.complete_list u hw
    · exact PathUAM.EvenFinitePrune.Concrete.q50_b1.complete_list u hw
  · intro s
    cases s
    · exact PathUAM.EvenFiniteInteger.Certificates.q50_b0.positive_gap
    · exact PathUAM.EvenFiniteInteger.Certificates.q50_b1.positive_gap

theorem q56_grid (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ ≠ 0) :
    UniformGridMixing 55 (27*(27+1)+1) t0 δ := by
  apply even_uniform_grid_of_finite_relations 27 (by decide) (by decide)
    PathUAM.EvenFiniteInteger.Certificates.q56.R t0 δ hδ hd
  · intro s u hw
    cases s
    · exact PathUAM.EvenFinitePrune.Concrete.q56_b1.complete_list u hw
    · exact PathUAM.EvenFinitePrune.Concrete.q56_b0.complete_list u hw
  · intro s
    cases s
    · exact PathUAM.EvenFiniteInteger.Certificates.q56_b1.positive_gap
    · exact PathUAM.EvenFiniteInteger.Certificates.q56_b0.positive_gap

theorem q70_grid (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ ≠ 0) :
    UniformGridMixing 69 (34*(34+1)+1) t0 δ := by
  apply even_uniform_grid_of_finite_relations 34 (by decide) (by decide)
    PathUAM.EvenFiniteInteger.Certificates.q70.R t0 δ hδ hd
  · intro s u hw
    cases s
    · exact PathUAM.EvenFinitePrune.Concrete.q70_b0.complete_list u hw
    · exact PathUAM.EvenFinitePrune.Concrete.q70_b1.complete_list u hw
  · intro s
    cases s
    · exact PathUAM.EvenFiniteInteger.Certificates.q70_b0.positive_gap
    · exact PathUAM.EvenFiniteInteger.Certificates.q70_b1.positive_gap

end PathUAM.GridPathReadout.FiniteEven
#print axioms PathUAM.GridPathReadout.FiniteEven.q40_grid
#print axioms PathUAM.GridPathReadout.FiniteEven.q50_grid
#print axioms PathUAM.GridPathReadout.FiniteEven.q56_grid
#print axioms PathUAM.GridPathReadout.FiniteEven.q70_grid
