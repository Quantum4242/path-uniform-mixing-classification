import PathUAM.PathEvenCentral35

/-! DP III §4.4: antisymmetric central 35 axes. An elementary
triangle inequality bounds the row/column axes by one, so a tiny
kernel-checked enumeration replaces the 36,365 tuple search. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenCentral35

def antiWeight (a b c d e : ℤ) : ℕ :=
  a.natAbs+b.natAbs+c.natAbs+d.natAbs+e.natAbs+
  (a+c).natAbs+(a-c).natAbs+(a+d).natAbs+(a-d).natAbs+
  (a+e).natAbs+(a-e).natAbs+
  (b+c).natAbs+(b-c).natAbs+(b+d).natAbs+(b-d).natAbs+
  (b+e).natAbs+(b-e).natAbs

def antiVec (x : Axis) : Fin 17 → ℤ :=
  ![x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2,
    x.1+x.2.2.1,x.1-x.2.2.1,x.1+x.2.2.2.1,x.1-x.2.2.2.1,
    x.1+x.2.2.2.2,x.1-x.2.2.2.2,
    x.2.1+x.2.2.1,x.2.1-x.2.2.1,x.2.1+x.2.2.2.1,x.2.1-x.2.2.2.1,
    x.2.1+x.2.2.2.2,x.2.1-x.2.2.2.2]

theorem anti_pair_lower (x y : ℤ) :
    2*x.natAbs≤(x+y).natAbs+(x-y).natAbs ∧
    2*y.natAbs≤(x+y).natAbs+(x-y).natAbs := by
  have H := Int.natAbs_add_le (x+y) (x-y)
  have H' := Int.natAbs_sub_le (x+y) (x-y)
  rw [show x+y+(x-y)=2*x by ring,Int.natAbs_mul] at H
  rw [show x+y-(x-y)=2*y by ring,Int.natAbs_mul] at H'
  norm_num at H H'
  exact ⟨H,H'⟩

theorem anti_axis_bounds (a b c d e : ℤ) (h : antiWeight a b c d e≤10)
    (ha : a≠0 ∨ b≠0) (hb : c≠0 ∨ d≠0 ∨ e≠0) :
    a.natAbs≤1 ∧ b.natAbs≤1 ∧ c.natAbs≤1 ∧ d.natAbs≤1 ∧ e.natAbs≤1 := by
  obtain ⟨h1,h1'⟩ := anti_pair_lower a c
  obtain ⟨h2,h2'⟩ := anti_pair_lower a d
  obtain ⟨h3,h3'⟩ := anti_pair_lower a e
  obtain ⟨h4,h4'⟩ := anti_pair_lower b c
  obtain ⟨h5,h5'⟩ := anti_pair_lower b d
  obtain ⟨h6,h6'⟩ := anti_pair_lower b e
  have hrow : 1≤a.natAbs+b.natAbs := by rcases ha with ha|ha <;> omega
  have hcol : 1≤c.natAbs+d.natAbs+e.natAbs := by rcases hb with hb|hb|hb <;> omega
  unfold antiWeight at h
  have hA : a.natAbs+b.natAbs≤1 := by omega
  have hC : c.natAbs≤1 := by omega
  have hD : d.natAbs≤1 := by omega
  have hE : e.natAbs≤1 := by omega
  exact ⟨by omega,by omega,hC,hD,hE⟩

def ternary : Finset ℤ := {-1,0,1}
def antiCatalog : Finset Axis :=
  (ternary.product (ternary.product (ternary.product (ternary.product ternary)))).filter
    (fun x => mixed x ∧ antiWeight x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2≤10)

theorem anti_catalog_card : antiCatalog.card=24 := by decide +kernel

theorem anti_catalog_shape (x : Axis) (hx : x∈antiCatalog) :
    signature (antiVec x)=(10,9) ∧ ∀ i,(antiVec x i).natAbs≤2 := by
  have H : ∀ x∈antiCatalog,
      signature (antiVec x)=(10,9) ∧ ∀ i,(antiVec x i).natAbs≤2 := by decide +kernel
  exact H x hx

theorem ternary_mem (x : ℤ) (h : x.natAbs≤1) : x∈ternary := by
  have H : x= -1 ∨ x=0 ∨ x=1 := by omega
  rcases H with rfl|rfl|rfl <;> decide

theorem mixed_anti_catalog (a b c d e : ℤ)
    (h : antiWeight a b c d e≤10)
    (ha : a≠0 ∨ b≠0) (hb : c≠0 ∨ d≠0 ∨ e≠0) :
    (a,b,c,d,e)∈antiCatalog := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := anti_axis_bounds a b c d e h ha hb
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨ternary_mem a h1,Finset.mem_product.mpr
      ⟨ternary_mem b h2,Finset.mem_product.mpr
        ⟨ternary_mem c h3,Finset.mem_product.mpr ⟨ternary_mem d h4,ternary_mem e h5⟩⟩⟩⟩,
    ⟨⟨ha,hb⟩,h⟩⟩

end PathUAM.EvenCentral35
#print axioms PathUAM.EvenCentral35.anti_pair_lower
#print axioms PathUAM.EvenCentral35.anti_axis_bounds
#print axioms PathUAM.EvenCentral35.anti_catalog_card
#print axioms PathUAM.EvenCentral35.anti_catalog_shape
#print axioms PathUAM.EvenCentral35.ternary_mem
#print axioms PathUAM.EvenCentral35.mixed_anti_catalog
