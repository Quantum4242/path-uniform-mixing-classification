import PathUAM.PathGridOddTransport

/-! The first three admissible odd moduli, with the same prescribed grid
and exact support bound as the manuscript. The q=3 law is Haar itself;
q=5 and q=7 use the strictly interior small-norm correction. -/
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace PathUAM.GridPathReadout

theorem odd_uniform_grid_two (t0 δ : ℝ)
    (hδ : IsAlgebraic ℤ δ) (hd : δ ≠ 0) :
    UniformGridMixing 2 2 t0 δ := by
  have henergy (i : Fin 1) : OddMoments.energy 1 i = -1 := by
    have hi : i.val=0 := by omega
    unfold OddMoments.energy
    rw [hi]
    have he : (2*Real.pi/(2*(1:ℝ)+1))*((0:ℝ)+1) =
        Real.pi-Real.pi/3 := by ring
    change 2*Real.cos ((2*Real.pi/(2*(1:ℝ)+1))*((0:ℝ)+1)) = -1
    rw [he,Real.cos_pi_sub,Real.cos_pi_div_three]
    norm_num
  have hy (x : OddMoments.Target 1) :
      OddMoments.expectation 1 ((1 : C(OddMoments.H 1,ℝ))*OddMoments.moment x) =
        OddMoments.pathTarget 1 x := by
    rw [one_mul]
    change (∫ z, Phase.cosine (OddMoments.energy 1) (OddMoments.code x) z
      ∂Phase.law (OddMoments.energy 1))=OddMoments.pathTarget 1 x
    rw [Phase.haar_cosine]
    rcases x with ⟨⟨i,j⟩,h⟩|⟨⟨i,j⟩,h⟩
    · exact (h.ne (Subsingleton.elim i j)).elim
    · have hi : i=0 := Subsingleton.elim _ _
      have hj : j=0 := Subsingleton.elim _ _
      subst i
      subst j
      norm_num [OddMoments.pathTarget,OddMoments.code,Phase.freq,
        OddMoments.unit,Fin.sum_univ_one,henergy]
  exact odd_uniform_grid_of_density 1 t0 δ hδ hd 1 (by simp)
    (by simp [OddMoments.expectation]) hy

theorem odd_uniform_grid_five_seven (m : ℕ) (h : m=2 ∨ m=3)
    (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ ≠ 0) :
    UniformGridMixing (2*m) (m^2+1) t0 δ := by
  have h3 : ¬3∣2*m+1 := by rcases h with rfl|rfl <;> decide
  apply odd_uniform_grid_of_correction m h3 t0 δ hδ hd 0 1 one_pos
    (fun z => by simp)
  have hs : ∑ x, |OddMoments.pathTarget m x| =
      (Fintype.card {p : Fin m × Fin m // p.1 < p.2} : ℝ) *
        |-(1/(2*(m:ℝ)))| := by
    rw [Fintype.sum_sum_type]
    simp [OddMoments.pathTarget]
  simp only [one_mul,zero_mul,map_zero,sub_zero]
  rw [hs]
  rcases h with rfl|rfl
  · rw [show Fintype.card {p : Fin 2 × Fin 2 // p.1 < p.2}=1 by decide]
    norm_num
  · rw [show Fintype.card {p : Fin 3 × Fin 3 // p.1 < p.2}=3 by decide]
    norm_num

end PathUAM.GridPathReadout
#print axioms PathUAM.GridPathReadout.odd_uniform_grid_two
#print axioms PathUAM.GridPathReadout.odd_uniform_grid_five_seven
