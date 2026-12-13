import PathUAM.PathEvenFreeCoverage
import PathUAM.PathGridFiniteEvenDispatch

/-! Complete arithmetic dispatch of all even moduli q >= 10.
The small q=4,6,8 densities are deliberately separate. -/
noncomputable section
namespace PathUAM.Classification

theorem even_grid_ge_four (m : ℕ) (hm : 4≤m)
    (h3 : ¬3∣EvenParity.modulus m)
    (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ ≠ 0) :
    GridPathReadout.UniformGridMixing (2*m+1) (m*(m+1)+1) t0 δ := by
  by_cases hl : 70≤m
  · exact GridPathReadout.even_uniform_grid_large m hl h3 t0 δ hδ hd
  · rcases even_small_arithmetic m hm (by omega) h3 with he|⟨h5,h7⟩
    · exact GridPathReadout.even_uniform_grid_exception m he t0 δ hδ hd
    · exact even_grid_free m hm h3 h5 h7 t0 δ hδ hd

theorem even_sufficient_ge_four (m : ℕ) (hm : 4≤m)
    (h3 : ¬3∣EvenParity.modulus m) : Walk.UniformAverageMixing (2*m+1) :=
  GridPathReadout.grid_implies_uniform (even_grid_ge_four m hm h3 0 1 (by
    exact isAlgebraic_one) one_ne_zero)

end PathUAM.Classification
#print axioms PathUAM.Classification.even_grid_ge_four
#print axioms PathUAM.Classification.even_sufficient_ge_four
