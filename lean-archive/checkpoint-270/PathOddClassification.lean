import PathUAM.PathZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZPartI
import PathUAM.PathZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZTripleQ9
import PathUAM.PathNecessityPhysical

/-! Assemble Parts I and II on the actual path mixing predicate.
This is the odd-modulus classification, not the even or grid theorem. -/
noncomputable section
namespace PathUAM.Classification

def Admissible (q : ℕ) : Prop :=
  (¬15∣q) ∧ (¬21∣q) ∧ ((¬6∣q) ∨ q=6)

theorem odd_sufficient {q : ℕ} (hq : 3≤q) (ho : q%2=1)
    (h15 : ¬15∣q) (h21 : ¬21∣q) :
    Walk.UniformAverageMixing (q-1) := by
  let m := q/2
  have hm : 1≤m := by dsimp [m]; omega
  have he : q=2*m+1 := by dsimp [m]; omega
  have heN : q-1=2*m := by omega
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
    exact TripleQ9.uniform_partII b h5 h7
  · exact PartI.uniform_odd_non3 m hm (by simpa only [← he] using h3)

theorem odd_classification {q : ℕ} (hq : 3≤q) (ho : q%2=1) :
    Walk.UniformAverageMixing (q-1) ↔ Admissible q := by
  constructor
  · exact Necessity.necessary_arithmetic hq
  · intro h
    exact odd_sufficient hq ho h.1 h.2.1

end PathUAM.Classification
#print axioms PathUAM.Classification.odd_sufficient
#print axioms PathUAM.Classification.odd_classification
