import PathUAM.PathGridFiniteEven
import PathUAM.PathEvenFiniteGapCases3

/-! Prescribed-grid readouts of the original finite exception certificates. -/
noncomputable section
namespace PathUAM.GridPathReadout.FiniteEven

theorem q112_grid (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ ≠ 0) :
    UniformGridMixing 111 (55*(55+1)+1) t0 δ := by
  apply even_uniform_grid_of_finite_relations 55 (by decide) (by decide)
    PathUAM.EvenFiniteInteger.Certificates.q112.R t0 δ hδ hd
  · intro s u hw
    cases s
    · exact PathUAM.EvenFinitePrune.Concrete.q112_b1.complete_list u hw
    · exact PathUAM.EvenFinitePrune.Concrete.q112_b0.complete_list u hw
  · intro s
    cases s
    · exact PathUAM.EvenFiniteInteger.Certificates.q112_b1.positive_gap
    · exact PathUAM.EvenFiniteInteger.Certificates.q112_b0.positive_gap

theorem q130_grid (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ ≠ 0) :
    UniformGridMixing 129 (64*(64+1)+1) t0 δ := by
  apply even_uniform_grid_of_finite_relations 64 (by decide) (by decide)
    PathUAM.EvenFiniteInteger.Certificates.q130.R t0 δ hδ hd
  · intro s u hw
    cases s
    · exact PathUAM.EvenFinitePrune.Concrete.q130_b0.complete_list u hw
    · exact PathUAM.EvenFinitePrune.Concrete.q130_b1.complete_list u hw
  · intro s
    cases s
    · exact PathUAM.EvenFiniteInteger.Certificates.q130_b0.positive_gap
    · exact PathUAM.EvenFiniteInteger.Certificates.q130_b1.positive_gap

theorem q140_grid (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ ≠ 0) :
    UniformGridMixing 139 (69*(69+1)+1) t0 δ := by
  apply even_uniform_grid_of_finite_relations 69 (by decide) (by decide)
    PathUAM.EvenFiniteInteger.Certificates.q140.R t0 δ hδ hd
  · intro s u hw
    cases s
    · exact PathUAM.EvenFinitePrune.Concrete.q140_b1.complete_list u hw
    · exact PathUAM.EvenFinitePrune.Concrete.q140_b0.complete_list u hw
  · intro s
    cases s
    · exact PathUAM.EvenFiniteInteger.Certificates.q140_b1.positive_gap
    · exact PathUAM.EvenFiniteInteger.Certificates.q140_b0.positive_gap

end PathUAM.GridPathReadout.FiniteEven
#print axioms PathUAM.GridPathReadout.FiniteEven.q112_grid
#print axioms PathUAM.GridPathReadout.FiniteEven.q130_grid
#print axioms PathUAM.GridPathReadout.FiniteEven.q140_grid
