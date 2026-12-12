import PathUAM.PathEvenSignedLabelCount
import PathUAM.PathAdditiveArray

/-! DP III §4.3. Count the selected paired-axis masks and their signed
images. The selected-axis transport and physical coverage are separate
obligations. Here r,s are the numbers of nonzero inversion pairs on
the two prime axes, and u,v count the selected pairs, not root entries. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenLargeMixedCount

def masks (r s u v : ℕ) : Finset (Finset (Fin r) × Finset (Fin s)) :=
  ((Finset.univ : Finset (Fin r)).powersetCard u).product
    ((Finset.univ : Finset (Fin s)).powersetCard v)

theorem mem_masks (r s u v : ℕ) (a : Finset (Fin r)) (b : Finset (Fin s)) :
    (a,b)∈masks r s u v ↔ a.card=u ∧ b.card=v := by
  classical
  simp [masks,Finset.mem_powersetCard]

theorem masks_card (r s u v : ℕ) :
    (masks r s u v).card=r.choose u*s.choose v := by
  classical
  simp [masks,Finset.card_product,Finset.card_powersetCard]

theorem signed_masks_bound {G : Type*} [AddCommGroup G] [DecidableEq G]
    (r s u v : ℕ) (F : Finset (Fin r) × Finset (Fin s) → G)
    (R : Finset G)
    (hR : ∀ z∈R, ∃ a : Finset (Fin r), ∃ b : Finset (Fin s),
      a.card=u ∧ b.card=v ∧ (z=F (a,b) ∨ z= -F (a,b))) :
    R.card≤2*(r.choose u*s.choose v) := by
  classical
  have hcov : ∀ z∈R, ∃ x∈masks r s u v, ∃ d : Bool,
      z=EvenSignedLabelCount.signed F x d := by
    intro z hz
    obtain ⟨a,b,ha,hb,hz'⟩ := hR z hz
    have hx := (mem_masks r s u v a b).mpr ⟨ha,hb⟩
    rcases hz' with he|he
    · exact ⟨(a,b),hx,true,by simpa [EvenSignedLabelCount.signed] using he⟩
    · exact ⟨(a,b),hx,false,by simpa [EvenSignedLabelCount.signed] using he⟩
  have H := EvenSignedLabelCount.one_count (masks r s u v) F R hcov
  rw [masks_card] at H
  exact H

/-- Baseline count of nonzero root entries off the selected rectangle,
with 2u and 2v selected nonzero axis entries. -/
def baseline (r s u v : ℕ) : ℕ :=
  2*u*(2*s+1-2*v)+(2*r+1-2*u)*(2*v)

/-- Exact finite enumeration of the admissible selected pair counts.
The five conductors are (5,11), (5,13), (5,17), (7,11), (7,13).
Every admissible rectangle has at least two paired rows and columns,
and has room for at most one nonzero paired intersection. -/
theorem large_baseline_shapes (r s u v : ℕ)
    (hrs : (r=2 ∧ s=5) ∨ (r=2 ∧ s=6) ∨ (r=2 ∧ s=8) ∨
      (r=3 ∧ s=5) ∨ (r=3 ∧ s=6))
    (hu : 0<u) (hv : 0<v) (hU : u≤r) (hV : v≤s)
    (hb : baseline r s u v≤20) :
    ((r=2 ∧ s=5 ∧ u=2 ∧ v=4 ∧ baseline r s u v=20) ∨
     (r=2 ∧ s=5 ∧ u=2 ∧ v=5 ∧ baseline r s u v=14) ∨
     (r=2 ∧ s=6 ∧ u=2 ∧ v=6 ∧ baseline r s u v=16) ∨
     (r=2 ∧ s=8 ∧ u=2 ∧ v=8 ∧ baseline r s u v=20) ∨
     (r=3 ∧ s=5 ∧ u=3 ∧ v=5 ∧ baseline r s u v=16) ∨
     (r=3 ∧ s=6 ∧ u=3 ∧ v=6 ∧ baseline r s u v=18)) := by
  rcases hrs with h|h|h|h|h <;> rcases h with ⟨rfl,rfl⟩ <;>
    interval_cases u <;> interval_cases v <;> norm_num [baseline] at *

theorem large_shape_room (r s u v : ℕ)
    (hrs : (r=2 ∧ s=5) ∨ (r=2 ∧ s=6) ∨ (r=2 ∧ s=8) ∨
      (r=3 ∧ s=5) ∨ (r=3 ∧ s=6))
    (hu : 0<u) (hv : 0<v) (hU : u≤r) (hV : v≤s)
    (hb : baseline r s u v≤20) (k : ℕ)
    (hk : baseline r s u v+4*k≤20) :
    2≤u ∧ 2≤v ∧ k≤1 ∧ 14≤baseline r s u v := by
  rcases large_baseline_shapes r s u v hrs hu hv hU hV hb with h|h|h|h|h|h <;> omega

/-- The actual root length is twice the physical absolute mass. Once
all selected intersections vanish the common magnitude is forced to 1. -/
theorem large_magnitude_one (B A : ℕ) (hB : 14≤B) (hA : 0<A)
    (hm : B*A≤20) : A=1 := by
  have h := Nat.mul_le_mul_right A hB
  omega

theorem mask_inventory :
    2*(2.choose 2*5.choose 4)=10 ∧
    2*(2.choose 2*5.choose 5)=2 ∧
    2*(2.choose 2*6.choose 6)=2 ∧
    2*(2.choose 2*8.choose 8)=2 ∧
    2*(3.choose 3*5.choose 5)=2 ∧
    2*(3.choose 3*6.choose 6)=2 := by decide

end PathUAM.EvenLargeMixedCount
#print axioms PathUAM.EvenLargeMixedCount.mem_masks
#print axioms PathUAM.EvenLargeMixedCount.masks_card
#print axioms PathUAM.EvenLargeMixedCount.signed_masks_bound
#print axioms PathUAM.EvenLargeMixedCount.large_baseline_shapes
#print axioms PathUAM.EvenLargeMixedCount.large_shape_room
#print axioms PathUAM.EvenLargeMixedCount.large_magnitude_one
#print axioms PathUAM.EvenLargeMixedCount.mask_inventory
