import PathUAM.PathZZZZZZZZZZZZZZZZZZZZNoncentral35
import PathUAM.PathZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZCentralMixedCount

/-! DP I §3.4: classify components of spectral weight at most five.
The finite central table is reused through its exact relation theorem;
no ambient coset decomposition is assumed to have been proved here. -/
namespace PathUAM.Component35Short
open scoped BigOperators
open Q35

/-- The only nonzero centered half-axis tuples of weight at most five. -/
def shortFive : List Axes := [(-1,-1,1,1,1), (1,1,-1,-1,-1),
  (0,0,-1,0,0), (0,0,0,-1,0), (0,0,0,0,-1),
  (0,0,1,0,0), (0,0,0,1,0), (0,0,0,0,1)]

private def tupleWeight : Axes → ℕ
  | (a,b,c,d,e) => axisWeight a b c d e

private def tupleCharge : Axes → ℤ
  | (a,b,c,d,e) => 7*(a+b)+5*(c+d+e)

private def smallCheck (u : Axes) : Bool :=
  if 0 < tupleWeight u ∧ tupleWeight u ≤ 5 then
    decide (tupleWeight u = 5 ∧ u ∈ shortFive ∧
      (tupleCharge u = 1 ∨ tupleCharge u = -1 ∨ tupleCharge u = 5 ∨ tupleCharge u = -5))
  else true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem short_checked : shortAxes.all smallCheck = true := by decide +kernel

/-- Central components of positive weight at most five have weight five,
and their charges and actual half-axes belong to the eight listed cases. -/
theorem central_short (a b c d e : ℤ) (hpos : 0 < axisWeight a b c d e)
    (hsmall : axisWeight a b c d e ≤ 5) :
    axisWeight a b c d e = 5 ∧ (a,b,c,d,e) ∈ shortFive ∧
    (7*(a+b)+5*(c+d+e)=1 ∨ 7*(a+b)+5*(c+d+e)= -1 ∨
     7*(a+b)+5*(c+d+e)=5 ∨ 7*(a+b)+5*(c+d+e)= -5) := by
  have hw : OddMoments.weight (lattice a b c d e) ≤ 10 := by
    rw [weight_eq]
    omega
  have hz : Phase.freq (OddMoments.energy 17) (lattice a b c d e) = 0 :=
    (kernel _).mpr ⟨a,b,c,d,e,rfl⟩
  have hmem := (relation_iff_mem _ hw).mp hz
  change lattice a b c d e ∈ (shortAxes.map fromAxes).toFinset at hmem
  obtain ⟨u,hu,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
  rcases u with ⟨a',b',c',d',e'⟩
  change lattice a' b' c' d' e' = lattice a b c d e at he
  have ha := congrFun he (6 : Fin 17)
  have hb := congrFun he (13 : Fin 17)
  have hc := congrFun he (4 : Fin 17)
  have hd := congrFun he (9 : Fin 17)
  have hd' := congrFun he (14 : Fin 17)
  change a'=a at ha
  change b'=b at hb
  change c'=c at hc
  change d'=d at hd
  change e'=e at hd'
  subst a'; subst b'; subst c'; subst d'; subst e'
  have ht := List.all_eq_true.mp short_checked (a,b,c,d,e) hu
  unfold smallCheck at ht
  rw [if_pos (show 0 < tupleWeight (a,b,c,d,e) ∧ tupleWeight (a,b,c,d,e) ≤ 5 from ⟨hpos,hsmall⟩)] at ht
  exact of_decide_eq_true ht

/-- A noncentral array with two unequal rows costs at least seven.
At weight at most five all rows must therefore have the same axis value. -/
theorem noncentral_constant (a : Fin 5 → ℤ) (b : Fin 7 → ℤ)
    (h : Noncentral35.weight a b ≤ 5) : ∀ i, a i = a 0 := by
  intro i
  by_contra hi
  have hlow : (∑ _j : Fin 7, (1 : ℤ)) ≤ Noncentral35.weight a b := by
    unfold Noncentral35.weight
    apply Finset.sum_le_sum
    intro j _
    exact Noncentral35.column_lower a b ⟨i,0,hi⟩ j
  norm_num at hlow
  omega

/-- With all rows constant, a positive weight at most five is exactly
one full column of sign ±1. This is a genuine prime 5-cycle. -/
theorem noncentral_short (a : Fin 5 → ℤ) (b : Fin 7 → ℤ)
    (hp : 0 < Noncentral35.weight a b) (hw : Noncentral35.weight a b ≤ 5) :
    ∃ j0 : Fin 7, ∃ A : ℤ, (A = 1 ∨ A = -1) ∧
      Noncentral35.weight a b = 5 ∧ Noncentral35.charge a b = 5*A ∧
      ∀ i j, a i+b j = if j=j0 then A else 0 := by
  have ha := noncentral_constant a b hw
  let z : Fin 7 → ℤ := fun j => a 0+b j
  have hweight : Noncentral35.weight a b = 5*(∑ j, |z j|) := by
    unfold Noncentral35.weight Noncentral35.columnCost
    simp_rw [ha]
    change (∑ j : Fin 7, ∑ _i : Fin 5, |z j|) = _
    simp [Finset.sum_const,nsmul_eq_mul,Finset.mul_sum] <;> ring
  have hsum : (∑ j, |z j|) = 1 := by omega
  have hex : ∃ j, z j ≠ 0 := by
    by_contra hh
    push_neg at hh
    simp [hh] at hsum
  obtain ⟨j0,hj0⟩ := hex
  have hpos : 1 ≤ |z j0| := by have hh := abs_pos.mpr hj0; omega
  have hle : |z j0| ≤ ∑ j, |z j| :=
    Finset.single_le_sum (f := fun j => |z j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j0)
  have hone : |z j0|=1 := by omega
  have hs := Finset.sum_erase_add (Finset.univ : Finset (Fin 7))
    (fun j => |z j|) (Finset.mem_univ j0)
  have hflat : ∀ j, j ≠ j0 → z j=0 := by
    intro j hj
    have hm := Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩
    have hle' := Finset.single_le_sum (f := fun j => |z j|) (fun j _ => abs_nonneg _) hm
    have hz : |z j|=0 := by
      have hn := abs_nonneg (z j)
      omega
    exact abs_eq_zero.mp hz
  have hsign : z j0=1 ∨ z j0= -1 := by
    by_cases h : 0 ≤ z j0
    · exact Or.inl (by simpa only [abs_of_nonneg h] using hone)
    · rw [abs_of_nonpos (show z j0 ≤ 0 by omega)] at hone
      exact Or.inr (by omega)
  have hzsum : (∑ j, z j)=z j0 := by
    rw [Finset.sum_eq_single j0]
    · intro j _ hj; exact hflat j hj
    · simp
  have hcharge : Noncentral35.charge a b = 5*z j0 := by
    unfold Noncentral35.charge
    simp_rw [ha]
    change (∑ j : Fin 7, ∑ _i : Fin 5, z j) = _
    simp [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,hzsum]
  refine ⟨j0,z j0,hsign,by omega,hcharge,?_⟩
  intro i j
  rw [ha i]
  change z j = if j=j0 then z j0 else 0
  by_cases hj : j=j0
  · simp [hj]
  · simpa only [if_neg hj] using hflat j hj

/-- A noncentral weight-five component and another weight-five component
can have total charge zero or two only when their charges are opposite
five-cycle charges. The central ±1 possibilities are excluded. -/
theorem two_component_charge (x y : ℤ)
    (hx : x=5 ∨ x= -5) (hy : y=1 ∨ y= -1 ∨ y=5 ∨ y= -5)
    (h : x+y=0 ∨ x+y=2) : (x=5 ∧ y= -5) ∨ (x= -5 ∧ y=5) := by
  rcases hx with hx|hx <;> rcases hy with hy|hy|hy|hy <;> omega

end PathUAM.Component35Short
#print axioms PathUAM.Component35Short.central_short
#print axioms PathUAM.Component35Short.noncentral_constant
#print axioms PathUAM.Component35Short.noncentral_short
#print axioms PathUAM.Component35Short.two_component_charge
