import PathUAM.PathGridFiniteEven
import PathUAM.PathEvenFiniteGapCases2

/-! Prescribed-grid readouts of the original finite exception certificates. -/
noncomputable section
namespace PathUAM.GridPathReadout.FiniteEven

theorem q80_grid (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ ≠ 0) :
    UniformGridMixing 79 (39*(39+1)+1) t0 δ := by
  apply even_uniform_grid_of_finite_relations 39 (by decide) (by decide)
    PathUAM.EvenFiniteInteger.Certificates.q80.R t0 δ hδ hd
  · intro s u hw
    cases s
    · exact PathUAM.EvenFinitePrune.Concrete.q80_b1.complete_list u hw
    · exact PathUAM.EvenFinitePrune.Concrete.q80_b0.complete_list u hw
  · intro s
    cases s
    · exact PathUAM.EvenFiniteInteger.Certificates.q80_b1.positive_gap
    · exact PathUAM.EvenFiniteInteger.Certificates.q80_b0.positive_gap

theorem q98_grid (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ ≠ 0) :
    UniformGridMixing 97 (48*(48+1)+1) t0 δ := by
  apply even_uniform_grid_of_finite_relations 48 (by decide) (by decide)
    PathUAM.EvenFiniteInteger.Certificates.q98.R t0 δ hδ hd
  · intro s u hw
    cases s
    · exact PathUAM.EvenFinitePrune.Concrete.q98_b0.complete_list u hw
    · exact PathUAM.EvenFinitePrune.Concrete.q98_b1.complete_list u hw
  · intro s
    cases s
    · exact PathUAM.EvenFiniteInteger.Certificates.q98_b0.positive_gap
    · exact PathUAM.EvenFiniteInteger.Certificates.q98_b1.positive_gap

theorem q100_grid (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ ≠ 0) :
    UniformGridMixing 99 (49*(49+1)+1) t0 δ := by
  apply even_uniform_grid_of_finite_relations 49 (by decide) (by decide)
    PathUAM.EvenFiniteInteger.Certificates.q100.R t0 δ hδ hd
  · intro s u hw
    cases s
    · exact PathUAM.EvenFinitePrune.Concrete.q100_b1.complete_list u hw
    · exact PathUAM.EvenFinitePrune.Concrete.q100_b0.complete_list u hw
  · intro s
    cases s
    · exact PathUAM.EvenFiniteInteger.Certificates.q100_b1.positive_gap
    · exact PathUAM.EvenFiniteInteger.Certificates.q100_b0.positive_gap

theorem q110_grid (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ ≠ 0) :
    UniformGridMixing 109 (54*(54+1)+1) t0 δ := by
  apply even_uniform_grid_of_finite_relations 54 (by decide) (by decide)
    PathUAM.EvenFiniteInteger.Certificates.q110.R t0 δ hδ hd
  · intro s u hw
    cases s
    · exact PathUAM.EvenFinitePrune.Concrete.q110_b0.complete_list u hw
    · exact PathUAM.EvenFinitePrune.Concrete.q110_b1.complete_list u hw
  · intro s
    cases s
    · exact PathUAM.EvenFiniteInteger.Certificates.q110_b0.positive_gap
    · exact PathUAM.EvenFiniteInteger.Certificates.q110_b1.positive_gap

end PathUAM.GridPathReadout.FiniteEven
#print axioms PathUAM.GridPathReadout.FiniteEven.q80_grid
#print axioms PathUAM.GridPathReadout.FiniteEven.q98_grid
#print axioms PathUAM.GridPathReadout.FiniteEven.q100_grid
#print axioms PathUAM.GridPathReadout.FiniteEven.q110_grid
