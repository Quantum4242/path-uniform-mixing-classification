import PathUAM.PathEvenSmallRelations

/-! Explicit strictly positive small-even densities, expressed in cosine
coordinates. The high-frequency term in the two-mode sector leaves every
required low-order character coefficient unchanged. -/
noncomputable section
namespace PathUAM.Classification

def singletonDensity (N : ℝ) (b : Bool) (x : ℝ) : ℝ :=
  1-2/N*(2*x^2-1+(if b then x else 0))

theorem singleton_density_pos (N x : ℝ) (b : Bool)
    (hN : 0<N) (hlo : -1≤x) (hhi : x≤1)
    (hB : (if b then 4 else 2 : ℝ)<N) :
    0<singletonDensity N b x := by
  have hsq : x^2≤1 := by nlinarith [mul_nonneg (by linarith : 0≤1-x) (by linarith : 0≤1+x)]
  unfold singletonDensity
  cases b
  · simp at hB ⊢
    apply sub_pos.mpr
    have H : 2*(2*x^2-1)≤2 := by linarith
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ hN).mpr
    nlinarith
  · simp at hB ⊢
    apply sub_pos.mpr
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ hN).mpr
    nlinarith

def pairDensity (x y : ℝ) : ℝ :=
  1-2/7*((2*x^2-1)+(2*y^2-1)+2*x*y)+1/4*(2*x^2-1)*(2*y^2-1)

theorem pair_density_floor (x y : ℝ) (hx₁ : -1≤x) (hx₂ : x≤1)
    (hy₁ : -1≤y) (hy₂ : y≤1) :
    (3:ℝ)/28 ≤ pairDensity x y := by
  have hx : x^2≤1 := by nlinarith [mul_nonneg (by linarith : 0≤1-x) (by linarith : 0≤1+x)]
  have hy : y^2≤1 := by nlinarith [mul_nonneg (by linarith : 0≤1-y) (by linarith : 0≤1+y)]
  have hxy : x*y≤1 := by nlinarith only [hx,hy,sq_nonneg (x-y)]
  have hmul : 0≤(1-x^2)*(15/14-y^2) := mul_nonneg (by linarith) (by linarith)
  unfold pairDensity
  linarith only [hx,hy,hxy,hmul] <;> nlinarith only [hx,hy,hxy,hmul]

end PathUAM.Classification
#print axioms PathUAM.Classification.singleton_density_pos
#print axioms PathUAM.Classification.pair_density_floor
