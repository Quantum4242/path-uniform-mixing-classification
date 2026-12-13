import PathUAM.PathGridFiniteEven
import PathUAM.PathEvenFiniteGapCases0

/-! Prescribed-grid readouts of the original finite exception certificates. -/
noncomputable section
namespace PathUAM.GridPathReadout.FiniteEven

theorem q20_grid (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ ≠ 0) :
    UniformGridMixing 19 (9*(9+1)+1) t0 δ := by
  apply even_uniform_grid_of_finite_relations 9 (by decide) (by decide)
    PathUAM.EvenFiniteInteger.Certificates.q20.R t0 δ hδ hd
  · intro s u hw
    cases s
    · exact PathUAM.EvenFinitePrune.Pilot.q20_b1.complete_list u hw
    · exact PathUAM.EvenFinitePrune.Pilot.q20_b0.complete_list u hw
  · intro s
    cases s
    · exact PathUAM.EvenFiniteInteger.Certificates.q20_b1.positive_gap
    · exact PathUAM.EvenFiniteInteger.Certificates.q20_b0.positive_gap

theorem q28_grid (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ ≠ 0) :
    UniformGridMixing 27 (13*(13+1)+1) t0 δ := by
  apply even_uniform_grid_of_finite_relations 13 (by decide) (by decide)
    PathUAM.EvenFiniteInteger.Certificates.q28.R t0 δ hδ hd
  · intro s u hw
    cases s
    · exact PathUAM.EvenFinitePrune.Pilot.q28_b1.complete_list u hw
    · exact PathUAM.EvenFinitePrune.Pilot.q28_b0.complete_list u hw
  · intro s
    cases s
    · exact PathUAM.EvenFiniteInteger.Certificates.q28_b1.positive_gap
    · exact PathUAM.EvenFiniteInteger.Certificates.q28_b0.positive_gap

end PathUAM.GridPathReadout.FiniteEven
#print axioms PathUAM.GridPathReadout.FiniteEven.q20_grid
#print axioms PathUAM.GridPathReadout.FiniteEven.q28_grid
