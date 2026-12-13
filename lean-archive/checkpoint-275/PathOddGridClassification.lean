import PathUAM.PathGridPartI
import PathUAM.PathGridPartII
import PathUAM.PathOddClassification

/-! The complete odd-modulus prescribed-grid theorem, using the
same arithmetic split as the unrestricted classification. -/
noncomputable section
namespace PathUAM.Classification

theorem odd_grid_sufficient {q : ℕ} (hq : 3≤q) (ho : q%2=1)
    (h15 : ¬15∣q) (h21 : ¬21∣q)
    (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ≠0) :
    GridPathReadout.UniformGridMixing (q-1) ((q/2)^2+1) t0 δ := by
  let m := q/2
  have hm : 1≤m := by dsimp [m]; omega
  have he : q=2*m+1 := by dsimp [m]; omega
  have heN : q-1=2*m := by omega
  change GridPathReadout.UniformGridMixing (q-1) (m^2+1) t0 δ
  rw [heN]
  by_cases h3 : 3∣q
  · obtain ⟨k,hk⟩ := h3
    let b := m/3
    have hb : m=3*b+1 := by dsimp [b]; omega
    have h5 : ¬5∣2*(3*b+1)+1 := by
      rintro ⟨j,hj⟩
      apply h15
      refine ⟨j/3,?_⟩
      omega
    have h7 : ¬7∣2*(3*b+1)+1 := by
      rintro ⟨j,hj⟩
      apply h21
      refine ⟨j/3,?_⟩
      omega
    rw [hb]
    exact GridPathReadout.odd_grid_partII b h5 h7 t0 δ hδ hd
  · exact GridPathReadout.odd_grid_partI m hm (by simpa only [← he] using h3) t0 δ hδ hd

theorem odd_grid_classification {q : ℕ} (hq : 3≤q) (ho : q%2=1)
    (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ≠0) :
    GridPathReadout.UniformGridMixing (q-1) ((q/2)^2+1) t0 δ ↔ Admissible q := by
  constructor
  · intro h
    exact Necessity.necessary_arithmetic hq (GridPathReadout.grid_implies_uniform h)
  · intro h
    exact odd_grid_sufficient hq ho h.1 h.2.1 t0 δ hδ hd

end PathUAM.Classification
#print axioms PathUAM.Classification.odd_grid_sufficient
#print axioms PathUAM.Classification.odd_grid_classification
