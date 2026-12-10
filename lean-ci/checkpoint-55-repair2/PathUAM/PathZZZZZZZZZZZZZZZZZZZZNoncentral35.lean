import PathUAM.PathSupportGap
import Mathlib.Tactic.Linarith

/-! DP I §3.4, noncentral 5×7 additive arrays. A column of cost one
normalizes the row parameters. Two exceptional columns are incompatible
with the ten-unit budget. This proves the local mixed Type IV shape. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.Noncentral35

def columnCost (a : Fin 5 → ℤ) (b : Fin 7 → ℤ) (j : Fin 7) : ℤ :=
  ∑ i, |a i + b j|

def weight (a : Fin 5 → ℤ) (b : Fin 7 → ℤ) : ℤ := ∑ j, columnCost a b j

def charge (a : Fin 5 → ℤ) (b : Fin 7 → ℤ) : ℤ := ∑ j, ∑ i, (a i + b j)

private theorem abs_ge_one {x : ℤ} (h : x ≠ 0) : 1 ≤ |x| := by
  have hp := abs_pos.mpr h
  omega

private theorem column_has_nonzero (a : Fin 5 → ℤ) (b : Fin 7 → ℤ)
    (ha : ∃ i k, a i ≠ a k) (j : Fin 7) : ∃ i, a i + b j ≠ 0 := by
  obtain ⟨i,k,hik⟩ := ha
  by_cases h : a i + b j = 0
  · refine ⟨k,?_⟩
    intro hk
    apply hik
    omega
  · exact ⟨i,h⟩

theorem column_lower (a : Fin 5 → ℤ) (b : Fin 7 → ℤ)
    (ha : ∃ i k, a i ≠ a k) (j : Fin 7) : 1 ≤ columnCost a b j := by
  obtain ⟨i,hi⟩ := column_has_nonzero a b ha j
  have h := Finset.single_le_sum (f := fun i : Fin 5 => |a i + b j|)
    (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  exact (abs_ge_one hi).trans h

theorem exists_unit_column (a : Fin 5 → ℤ) (b : Fin 7 → ℤ)
    (ha : ∃ i k, a i ≠ a k) (hL : weight a b ≤ 10) :
    ∃ j, columnCost a b j = 1 := by
  by_contra hn
  push Not at hn
  have h : (∑ _j : Fin 7, (2 : ℤ)) ≤ weight a b := by
    unfold weight
    apply Finset.sum_le_sum
    intro j _
    have hj := column_lower a b ha j
    have hj' := hn j
    omega
  norm_num at h
  omega

/-- A unit column has a unique nonzero row, with value of absolute magnitude one. -/
theorem unit_column_shape (a : Fin 5 → ℤ) (b : Fin 7 → ℤ)
    (ha : ∃ i k, a i ≠ a k) (j0 : Fin 7) (hj0 : columnCost a b j0 = 1) :
    ∃ i0, |a i0 + b j0| = 1 ∧ ∀ i, i ≠ i0 → a i + b j0 = 0 := by
  obtain ⟨i0,hi0⟩ := column_has_nonzero a b ha j0
  let f := fun i : Fin 5 => |a i + b j0|
  have hf : 1 ≤ f i0 := abs_ge_one hi0
  have hu : f i0 ≤ columnCost a b j0 :=
    Finset.single_le_sum (f := f) (fun i _ => abs_nonneg _) (Finset.mem_univ i0)
  refine ⟨i0,show f i0 = 1 by omega,?_⟩
  intro i hi
  by_contra hz
  have hpos : 1 ≤ f i := abs_ge_one hz
  have hmem : i ∈ (Finset.univ : Finset (Fin 5)).erase i0 :=
    Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩
  have hs := Finset.single_le_sum (f := f) (fun k _ => abs_nonneg _) hmem
  have he := Finset.sum_erase_add (Finset.univ : Finset (Fin 5)) f (Finset.mem_univ i0)
  change (∑ k ∈ (Finset.univ : Finset (Fin 5)).erase i0, f k) + f i0 = columnCost a b j0 at he
  omega

/-- After normalizing at a unit column, every column has four repeated entries. -/
theorem column_formula (a : Fin 5 → ℤ) (b : Fin 7 → ℤ)
    (i0 : Fin 5) (j0 : Fin 7) (hz : ∀ i, i ≠ i0 → a i + b j0 = 0) (j : Fin 7) :
    columnCost a b j = 4*|b j-b j0| + |(a i0+b j0)+(b j-b j0)| := by
  let f := fun i : Fin 5 => |a i + b j|
  have he := Finset.sum_erase_add (Finset.univ : Finset (Fin 5)) f (Finset.mem_univ i0)
  change (∑ i ∈ (Finset.univ : Finset (Fin 5)).erase i0, f i) + f i0 = columnCost a b j at he
  have hs : (∑ i ∈ (Finset.univ : Finset (Fin 5)).erase i0, f i) = 4*|b j-b j0| := by
    calc
      _ = ∑ _i ∈ (Finset.univ : Finset (Fin 5)).erase i0, |b j-b j0| := by
        apply Finset.sum_congr rfl
        intro i hi
        have h := hz i (Finset.mem_erase.mp hi).1
        change |a i+b j| = |b j-b j0|
        congr 1
        omega
      _ = _ := by simp [Finset.card_erase_of_mem (Finset.mem_univ i0), nsmul_eq_mul]
  rw [hs] at he
  have ht : f i0 = |(a i0+b j0)+(b j-b j0)| := by
    change |a i0+b j| = _
    congr 1
    omega
  rw [ht] at he
  exact he.symm

/-- At most one column parameter differs from that of a unit column. -/
theorem unique_exception (a : Fin 5 → ℤ) (b : Fin 7 → ℤ)
    (ha : ∃ i k, a i ≠ a k) (hL : weight a b ≤ 10)
    (i0 : Fin 5) (j0 : Fin 7) (hz : ∀ i, i ≠ i0 → a i + b j0 = 0)
    (j1 j2 : Fin 7) (h1 : b j1 ≠ b j0) (h2 : b j2 ≠ b j0) : j1 = j2 := by
  by_contra hn
  have lower4 (j : Fin 7) (hj : b j ≠ b j0) : 4 ≤ columnCost a b j := by
    rw [column_formula a b i0 j0 hz j]
    have h := abs_ge_one (sub_ne_zero.mpr hj)
    have hp := abs_nonneg ((a i0+b j0)+(b j-b j0))
    omega
  let g := fun j : Fin 7 => (1 : ℤ) + (if j=j1 then 3 else 0) + (if j=j2 then 3 else 0)
  have hl : (∑ j, g j) ≤ weight a b := by
    unfold weight
    apply Finset.sum_le_sum
    intro j _
    by_cases he1 : j=j1
    · subst j
      simpa [g,hn] using lower4 j1 h1
    · by_cases he2 : j=j2
      · subst j
        simpa [g,he1] using lower4 j2 h2
      · simpa [g,he1,he2] using column_lower a b ha j
  have hg : (∑ j, g j) = 13 := by
    simp [g,Finset.sum_add_distrib]
  omega

/-- The ten-unit budget forces the two exceptional axis values to be ±1
and opposite. The resulting array is exactly the mixed Type IV rectangle. -/
theorem mixed_shape (a : Fin 5 → ℤ) (b : Fin 7 → ℤ)
    (ha : ∃ i k, a i ≠ a k) (hb : ∃ j l, b j ≠ b l)
    (hL : weight a b ≤ 10) :
    ∃ (i0 : Fin 5) (j1 : Fin 7) (A : ℤ), (A=1 ∨ A = -1) ∧
      ∀ i j, a i + b j = (if i=i0 then A else 0) - (if j=j1 then A else 0) := by
  obtain ⟨j0,hj0⟩ := exists_unit_column a b ha hL
  obtain ⟨i0,hA,hz⟩ := unit_column_shape a b ha j0 hj0
  have hb' : ∃ j, b j ≠ b j0 := by
    obtain ⟨j,l,hjl⟩ := hb
    by_cases h : b j = b j0
    · refine ⟨l,?_⟩
      intro hl
      exact hjl (h.trans hl.symm)
    · exact ⟨j,h⟩
  obtain ⟨j1,hj1⟩ := hb'
  have hflat (j : Fin 7) (hj : j ≠ j1) : b j = b j0 := by
    by_contra h
    exact hj (unique_exception a b ha hL i0 j0 hz j j1 h hj1)
  let A := a i0+b j0
  let B := b j1-b j0
  have hA' : |A| = 1 := hA
  have hB : 1 ≤ |B| := abs_ge_one (sub_ne_zero.mpr hj1)
  have hsum := Finset.sum_erase_add (Finset.univ : Finset (Fin 7)) (columnCost a b) (Finset.mem_univ j1)
  change (∑ j ∈ (Finset.univ : Finset (Fin 7)).erase j1, columnCost a b j) + columnCost a b j1 = weight a b at hsum
  have hrest : (∑ j ∈ (Finset.univ : Finset (Fin 7)).erase j1, columnCost a b j) = 6 := by
    calc
      _ = ∑ _j ∈ (Finset.univ : Finset (Fin 7)).erase j1, (1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [column_formula a b i0 j0 hz j,hflat j (Finset.mem_erase.mp hj).1]
        simpa [A] using hA'
      _ = _ := by simp [Finset.card_erase_of_mem (Finset.mem_univ j1)]
  have hcost : columnCost a b j1 = 4*|B|+|A+B| := column_formula a b i0 j0 hz j1
  rw [hrest,hcost] at hsum
  have hpos := abs_nonneg (A+B)
  have hzero : |A+B| = 0 := by omega
  have hAB : A+B=0 := abs_eq_zero.mp hzero
  have hsign : A=1 ∨ A = -1 := by
    by_cases h : 0 ≤ A
    · rw [abs_of_nonneg h] at hA'
      exact Or.inl hA'
    · rw [abs_of_nonpos (show A ≤ 0 by omega)] at hA'
      exact Or.inr (by omega)
  refine ⟨i0,j1,A,hsign,?_⟩
  intro i j
  by_cases hi : i=i0 <;> by_cases hj : j=j1
  · subst i; subst j
    simp only [if_pos rfl,sub_self]
    change a i0+b j1=0
    dsimp [A,B] at hAB
    omega
  · subst i
    have h := hflat j hj
    simp only [if_pos rfl,if_neg hj,sub_zero]
    change a i0 + b j = a i0 + b j0
    rw [h]
  · subst j
    have h := hz i hi
    simp only [if_neg hi,if_pos rfl,zero_sub]
    dsimp [A,B] at hAB ⊢
    omega
  · have h := hz i hi
    have h' := hflat j hj
    simp only [if_neg hi,if_neg hj,sub_self]
    omega

/-- The charge of an oriented Type IV array is 2A. -/
theorem shape_charge (a : Fin 5 → ℤ) (b : Fin 7 → ℤ)
    (i0 : Fin 5) (j1 : Fin 7) (A : ℤ)
    (h : ∀ i j, a i+b j = (if i=i0 then A else 0) - (if j=j1 then A else 0)) :
    charge a b = 2*A := by
  unfold charge
  simp_rw [h,Finset.sum_sub_distrib]
  simp [Finset.sum_const,nsmul_eq_mul]
  <;> ring

/-- Positive charge fixes the sign and identifies the actual matrix entries. -/
theorem positive_shape (a : Fin 5 → ℤ) (b : Fin 7 → ℤ)
    (ha : ∃ i k, a i ≠ a k) (hb : ∃ j l, b j ≠ b l)
    (hL : weight a b ≤ 10) (hQ : charge a b = 2) :
    ∃ i0 j1, ∀ i j, a i+b j = (if i=i0 then 1 else 0) - (if j=j1 then 1 else 0) := by
  obtain ⟨i0,j1,A,_,h⟩ := mixed_shape a b ha hb hL
  have hA := shape_charge a b i0 j1 A h
  have he : A = 1 := by omega
  exact ⟨i0,j1,by simpa only [he] using h⟩

end PathUAM.Noncentral35
#print axioms PathUAM.Noncentral35.column_lower
#print axioms PathUAM.Noncentral35.exists_unit_column
#print axioms PathUAM.Noncentral35.unit_column_shape
#print axioms PathUAM.Noncentral35.column_formula
#print axioms PathUAM.Noncentral35.unique_exception
#print axioms PathUAM.Noncentral35.mixed_shape
#print axioms PathUAM.Noncentral35.shape_charge
#print axioms PathUAM.Noncentral35.positive_shape
