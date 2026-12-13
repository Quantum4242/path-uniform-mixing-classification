import PathUAM.PathSmallEvenReadout
import PathUAM.PathEvenDispatch
import PathUAM.PathOddGridClassification

/-! Final theorem of the manuscript, with the exact support bound on
prescribed algebraic time grids. -/
noncomputable section
namespace PathUAM.Classification

def supportBound (q : ℕ) : ℕ :=
  if q%2=1 then (q/2)^2+1 else (q/2-1)*(q/2)+1

theorem grid_sufficient {q : ℕ} (hq : 3≤q) (h : Admissible q)
    (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ≠0) :
    GridPathReadout.UniformGridMixing (q-1) (supportBound q) t0 δ := by
  by_cases ho : q%2=1
  · simpa only [supportBound,if_pos ho] using odd_grid_sufficient hq ho h.1 h.2.1 t0 δ hδ hd
  · have he : q%2=0 := by omega
    let m := q/2-1
    have hm : 1≤m := by dsimp [m]; omega
    have hq' : q=2*(m+1) := by dsimp [m]; omega
    have hN : q-1=2*m+1 := by omega
    have hB : supportBound q=m*(m+1)+1 := by
      rw [supportBound,if_neg ho]
      have h2 : q/2=m+1 := by dsimp [m]; omega
      change m*(q/2)+1=m*(m+1)+1
      rw [h2]
    rw [hN,hB]
    by_cases hs : m≤3
    · exact SmallFourier.even_grid_small m hm hs t0 δ hδ hd
    · have hl : 4≤m := by omega
      have h3 : ¬3∣EvenParity.modulus m := by
        rintro ⟨k,hk⟩
        change 2*(m+1)=3*k at hk
        have h6 : 6∣q := ⟨k/2,by omega⟩
        rcases h.2.2 with hbad|heq
        · exact hbad h6
        · omega
      exact even_grid_ge_four m hl h3 t0 δ hδ hd

theorem grid_classification {q : ℕ} (hq : 3≤q)
    (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ≠0) :
    GridPathReadout.UniformGridMixing (q-1) (supportBound q) t0 δ ↔ Admissible q := by
  constructor
  · intro h
    exact Necessity.necessary_arithmetic hq (GridPathReadout.grid_implies_uniform h)
  · intro h
    exact grid_sufficient hq h t0 δ hδ hd

theorem uniform_average_mixing_iff {q : ℕ} (hq : 3≤q) :
    Walk.UniformAverageMixing (q-1) ↔
      (¬15∣q) ∧ (¬21∣q) ∧ ((¬6∣q) ∨ q=6) := by
  constructor
  · exact Necessity.necessary_arithmetic hq
  · intro h
    have hδ : IsAlgebraic ℤ (1:ℝ) := by exact isAlgebraic_one
    exact GridPathReadout.grid_implies_uniform (grid_sufficient hq h 0 1 hδ one_ne_zero)

end PathUAM.Classification
#print axioms PathUAM.Classification.grid_sufficient
#print axioms PathUAM.Classification.grid_classification
#print axioms PathUAM.Classification.uniform_average_mixing_iff
