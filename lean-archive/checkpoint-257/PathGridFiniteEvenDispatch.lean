import PathUAM.PathGridFiniteEvenCases0
import PathUAM.PathGridFiniteEvenCases1
import PathUAM.PathGridFiniteEvenCases2
import PathUAM.PathGridFiniteEvenCases3

noncomputable section
namespace PathUAM.GridPathReadout

/-- Exact dispatch across the thirteen finite exceptions listed in DP III §6. -/
theorem even_uniform_grid_exception (m : ℕ)
    (hm : m ∈ ({9,13,19,24,27,34,39,48,49,54,55,64,69} : Finset ℕ))
    (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ ≠ 0) :
    UniformGridMixing (2*m+1) (m*(m+1)+1) t0 δ := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact FiniteEven.q20_grid t0 δ hδ hd
  · exact FiniteEven.q28_grid t0 δ hδ hd
  · exact FiniteEven.q40_grid t0 δ hδ hd
  · exact FiniteEven.q50_grid t0 δ hδ hd
  · exact FiniteEven.q56_grid t0 δ hδ hd
  · exact FiniteEven.q70_grid t0 δ hδ hd
  · exact FiniteEven.q80_grid t0 δ hδ hd
  · exact FiniteEven.q98_grid t0 δ hδ hd
  · exact FiniteEven.q100_grid t0 δ hδ hd
  · exact FiniteEven.q110_grid t0 δ hδ hd
  · exact FiniteEven.q112_grid t0 δ hδ hd
  · exact FiniteEven.q130_grid t0 δ hδ hd
  · exact FiniteEven.q140_grid t0 δ hδ hd

/-- The large-modulus and exceptional finite branches share the same bound. -/
theorem even_uniform_grid_large_or_exception (m : ℕ)
    (hm : 70≤m ∨ m ∈ ({9,13,19,24,27,34,39,48,49,54,55,64,69} : Finset ℕ))
    (h3 : ¬3∣EvenParity.modulus m)
    (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ ≠ 0) :
    UniformGridMixing (2*m+1) (m*(m+1)+1) t0 δ := by
  rcases hm with hl|he
  · exact even_uniform_grid_large m hl h3 t0 δ hδ hd
  · exact even_uniform_grid_exception m he t0 δ hδ hd

end PathUAM.GridPathReadout
#print axioms PathUAM.GridPathReadout.even_uniform_grid_exception
#print axioms PathUAM.GridPathReadout.even_uniform_grid_large_or_exception
