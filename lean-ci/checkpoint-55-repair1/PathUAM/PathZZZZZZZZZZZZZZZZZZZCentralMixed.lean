import PathUAM.PathAdditiveArray
import PathUAM.PathZZZZZZZZZZZZZZZZZZCentral35Shapes
import Mathlib.Tactic.IntervalCases

/-! DP I §3.3. Paired nonzero axes of a central additive array.
The local classification is independent of the ambient modulus. The caller
must still prove that the localized spectral relation has this representation. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.CentralMixed

private def nz (x : ℤ) : ℤ := if x = 0 then 0 else 1

private theorem nz_le_abs (x : ℤ) : nz x ≤ |x| := by
  by_cases h : x = 0
  · simp [nz,h]
  · have hp := abs_pos.mpr h
    simp [nz,h]
    omega

def active {n : ℕ} (a : Fin n → ℤ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => a i ≠ 0)

private theorem mem_active {n : ℕ} (a : Fin n → ℤ) (i : Fin n) :
    i ∈ active a ↔ a i ≠ 0 := by simp [active]

private theorem sum_nz {n : ℕ} (a : Fin n → ℤ) :
    (∑ i, nz (a i)) = ((active a).card : ℤ) := by
  classical
  rw [active, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : a i = 0 <;> simp [nz,h]

def cross {r s : ℕ} (a : Fin r → ℤ) (b : Fin s → ℤ) : Finset (Fin r × Fin s) :=
  Finset.univ.filter (fun ij => a ij.1 ≠ 0 ∧ b ij.2 ≠ 0 ∧ a ij.1 + b ij.2 ≠ 0)

private theorem sum_cross {r s : ℕ} (a : Fin r → ℤ) (b : Fin s → ℤ) :
    (∑ i, ∑ j, if a i ≠ 0 ∧ b j ≠ 0 ∧ a i + b j ≠ 0 then (1 : ℤ) else 0) =
      ((cross a b).card : ℤ) := by
  classical
  rw [cross, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : a i ≠ 0 ∧ b j ≠ 0 ∧ a i + b j ≠ 0 <;> simp [h]

def weight {r s : ℕ} (a : Fin r → ℤ) (b : Fin s → ℤ) : ℤ :=
  (∑ i, |a i|) + (∑ j, |b j|) + 2 * (∑ i, ∑ j, |a i + b j|)

def charge {r s : ℕ} (a : Fin r → ℤ) (b : Fin s → ℤ) : ℤ :=
  (2*(s:ℤ)+1)*(∑ i, a i) + (2*(r:ℤ)+1)*(∑ j, b j)

def baseline (r s u v : ℤ) : ℤ := (2*s+1)*u + (2*r+1)*v - 4*u*v

private theorem cell (a b : ℤ) :
    nz (a+b) = nz a + nz b - 2*nz a*nz b +
      (if a ≠ 0 ∧ b ≠ 0 ∧ a+b ≠ 0 then 1 else 0) := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : a+b = 0 <;>
    simp [nz,ha,hb,hc] at * <;> omega

private theorem paired_support {r s : ℕ} (a : Fin r → ℤ) (b : Fin s → ℤ) :
    (∑ i, ∑ j, nz (a i+b j)) =
      (s:ℤ)*(∑ i, nz (a i)) + (r:ℤ)*(∑ j, nz (b j)) -
      2*(∑ i, nz (a i))*(∑ j, nz (b j)) + (cross a b).card := by
  classical
  calc
    _ = ∑ i, ∑ j, (nz (a i) + nz (b j) - 2*nz (a i)*nz (b j) +
        (if a i ≠ 0 ∧ b j ≠ 0 ∧ a i+b j ≠ 0 then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact cell (a i) (b j)
    _ = _ := by
      rw [← sum_cross a b]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      <;> ring

/-- Every paired cell contributes either zero, a single-axis contribution,
 or two further occupied coordinates in the spectral half-array. -/
theorem baseline_bound {r s : ℕ} (a : Fin r → ℤ) (b : Fin s → ℤ) :
    baseline r s (active a).card (active b).card + 2*(cross a b).card ≤ weight a b := by
  classical
  have hsum := paired_support a b
  have ha : (∑ i, nz (a i)) ≤ ∑ i, |a i| :=
    Finset.sum_le_sum (fun i _ => nz_le_abs (a i))
  have hb : (∑ j, nz (b j)) ≤ ∑ j, |b j| :=
    Finset.sum_le_sum (fun j _ => nz_le_abs (b j))
  have hc : (∑ i, ∑ j, nz (a i+b j)) ≤ ∑ i, ∑ j, |a i+b j| :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => nz_le_abs (a i+b j)))
  rw [sum_nz a] at ha
  rw [sum_nz b] at hb
  rw [sum_nz a, sum_nz b] at hsum
  unfold weight
  calc
    _ = ((active a).card : ℤ) + (active b).card + 2*(∑ i, ∑ j, nz (a i+b j)) := by
      rw [hsum]
      unfold baseline
      ring
    _ ≤ _ := by linarith only [ha,hb,hc]

/-- All six possible half-axis occupancy rows, with their exact lower bounds. -/
def Inventory (r s u v : ℤ) : Prop :=
  (r=2 ∧ s=5 ∧ u=2 ∧ v=4) ∨ (r=2 ∧ s=5 ∧ u=2 ∧ v=5) ∨
  (r=2 ∧ s=6 ∧ u=2 ∧ v=6) ∨ (r=2 ∧ s=8 ∧ u=2 ∧ v=8) ∨
  (r=3 ∧ s=5 ∧ u=3 ∧ v=5) ∨ (r=3 ∧ s=6 ∧ u=3 ∧ v=6)

def Conductors (r s : ℤ) : Prop :=
  (r=2 ∧ s=5) ∨ (r=2 ∧ s=6) ∨ (r=2 ∧ s=8) ∨ (r=3 ∧ s=5) ∨ (r=3 ∧ s=6)

set_option maxHeartbeats 2000000 in
theorem inventory (r s u v : ℤ) (h : Conductors r s)
    (hu : 1 ≤ u) (hu' : u ≤ r) (hv : 1 ≤ v) (hv' : v ≤ s)
    (hL : baseline r s u v ≤ 10) : Inventory r s u v := by
  rcases h with h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;>
    interval_cases u <;> interval_cases v <;> norm_num [baseline] at hL <;> norm_num [Inventory]

theorem inventory_bounds (r s u v : ℤ) (h : Inventory r s u v) :
    2 ≤ u ∧ 2 ≤ v ∧ 7 ≤ baseline r s u v := by
  rcases h with h|h|h|h|h|h <;> obtain ⟨rfl,rfl,rfl,rfl⟩ := h <;> norm_num [baseline]

private theorem another {n : ℕ} (a : Fin n → ℤ) (h : 2 ≤ (active a).card)
    (i : Fin n) (hi : a i ≠ 0) : ∃ k, a k ≠ 0 ∧ k ≠ i := by
  classical
  by_contra hn
  have hs : active a ⊆ {i} := by
    intro k hk
    rw [Finset.mem_singleton]
    by_contra hki
    exact hn ⟨k,(mem_active a k).mp hk,hki⟩
  have hc := Finset.card_le_card hs
  simp at hc
  omega

/-- The support budget forces every active intersection to vanish. -/
theorem intersections_zero {r s : ℕ} (a : Fin r → ℤ) (b : Fin s → ℤ)
    (hC : Conductors r s) (ha : 1 ≤ (active a).card) (hb : 1 ≤ (active b).card)
    (hL : weight a b ≤ 10) : ∀ i j, a i ≠ 0 → b j ≠ 0 → a i+b j = 0 := by
  classical
  have H := baseline_bound a b
  have ha' : (active a).card ≤ r := by simpa using Finset.card_le_univ (active a)
  have hb' : (active b).card ≤ s := by simpa using Finset.card_le_univ (active b)
  have hI := inventory r s (active a).card (active b).card hC
    (by exact_mod_cast ha) (by exact_mod_cast ha') (by exact_mod_cast hb) (by exact_mod_cast hb') (by omega)
  obtain ⟨hu,hv,hB⟩ := inventory_bounds r s _ _ hI
  have hc : (cross a b).card ≤ 1 := by omega
  have ha2 : 2 ≤ (active a).card := by exact_mod_cast hu
  have hb2 : 2 ≤ (active b).card := by exact_mod_cast hv
  apply AdditiveArray.at_most_one_implies_zero a b (fun i => a i ≠ 0) (fun j => b j ≠ 0)
    (another a ha2) (another b hb2)
  intro i j k l hi hj hk hl hij hkl
  have h1 : (i,j) ∈ cross a b := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hj,hij⟩
  have h2 : (k,l) ∈ cross a b := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk,hl,hkl⟩
  have he := Finset.card_le_one.mp hc (i,j) h1 (k,l) h2
  exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩

/-- The surviving axis values are a common nonzero integer and its negative. -/
theorem opposite_axes {r s : ℕ} (a : Fin r → ℤ) (b : Fin s → ℤ)
    (hC : Conductors r s) (ha : 1 ≤ (active a).card) (hb : 1 ≤ (active b).card)
    (hL : weight a b ≤ 10) :
    ∃ A : ℤ, A ≠ 0 ∧ (∀ i, a i = 0 ∨ a i = A) ∧ (∀ j, b j = 0 ∨ b j = -A) := by
  classical
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < (active a).card)
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (by omega : 0 < (active b).card)
  have hi' := (mem_active a i).mp hi
  have hj' := (mem_active b j).mp hj
  have hz := intersections_zero a b hC ha hb hL
  obtain ⟨h1,h2⟩ := AdditiveArray.constant_opposite_axes a b (fun i => a i ≠ 0)
    (fun j => b j ≠ 0) i j hi' hj' hz
  refine ⟨a i,hi',?_,?_⟩
  · intro k
    by_cases h : a k = 0
    · exact Or.inl h
    · exact Or.inr (h1 k h)
  · intro k
    by_cases h : b k = 0
    · exact Or.inl h
    · exact Or.inr (h2 k h)

/-- Exact weight and charge after the common-value reduction. -/
theorem weight_charge_of_axes {r s : ℕ} (a : Fin r → ℤ) (b : Fin s → ℤ)
    (A : ℤ) (hA : A ≠ 0) (ha : ∀ i, a i = 0 ∨ a i = A)
    (hb : ∀ j, b j = 0 ∨ b j = -A) :
    weight a b = baseline r s (active a).card (active b).card * |A| ∧
    charge a b = ((2*(s:ℤ)+1)*(active a).card - (2*(r:ℤ)+1)*(active b).card)*A := by
  classical
  have hsa : (∑ i, a i) = (∑ i, nz (a i))*A := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rcases ha i with h|h <;> simp [h,nz,hA]
  have hsb : (∑ j, b j) = (∑ j, nz (b j))*(-A) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rcases hb j with h|h <;> simp [h,nz,hA]
  have hwa : (∑ i, |a i|) = (∑ i, nz (a i))*|A| := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rcases ha i with h|h <;> simp [h,nz,hA]
  have hwb : (∑ j, |b j|) = (∑ j, nz (b j))*|A| := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rcases hb j with h|h <;> simp [h,nz,hA]
  have hwc : (∑ i, ∑ j, |a i+b j|) = (∑ i, ∑ j, nz (a i+b j))*|A| := by
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rcases ha i with h|h <;> rcases hb j with h'|h' <;> simp [h,h',nz,hA]
  have hc : cross a b = ∅ := by
    ext t
    rcases t with ⟨i,j⟩
    constructor
    · intro hh
      exfalso
      have H := (Finset.mem_filter.mp hh).2
      rcases ha i with h|h
      · exact H.1 h
      rcases hb j with h'|h'
      · exact H.2.1 h'
      · exact H.2.2 (by rw [h,h']; ring)
    · intro hh
      simp at hh
  have hs := paired_support a b
  rw [hc] at hs
  simp only [Finset.card_empty, Nat.cast_zero, add_zero] at hs
  rw [sum_nz a] at hsa hwa
  rw [sum_nz b] at hsb hwb
  rw [sum_nz a, sum_nz b] at hs
  constructor
  · unfold weight baseline
    rw [hwa,hwb,hwc,hs]
    ring
  · unfold charge
    rw [hsa,hsb]
    ring

/-- Arithmetic last step: after extracting the common value and the exact
 length and charge, only conductor 77 or the partial conductor 55 survives.
 This statement is over arbitrary integers, not a bounded list of q. -/
theorem final_rows (r s u v A : ℤ) (hI : Inventory r s u v) (hA : A ≠ 0)
    (hL : baseline r s u v * |A| ≤ 10)
    (hEven : (baseline r s u v * |A|) % 2 = 0)
    (hQ : ((2*s+1)*u-(2*r+1)*v)*A = -2 ∨
          ((2*s+1)*u-(2*r+1)*v)*A = 0 ∨
          ((2*s+1)*u-(2*r+1)*v)*A = 2) :
    (r=3 ∧ s=5 ∧ u=3 ∧ v=5 ∧ (A=1 ∨ A= -1)) ∨
    (r=2 ∧ s=5 ∧ u=2 ∧ v=4 ∧ (A=1 ∨ A= -1)) := by
  have hpos : 0 < |A| := abs_pos.mpr hA
  have ha1 := le_abs_self A
  have ha2 := neg_le_abs A
  rcases hI with h|h|h|h|h|h <;> obtain ⟨rfl,rfl,rfl,rfl⟩ := h <;>
    norm_num [baseline] at hL hEven hQ ⊢ <;> omega

/-- Full local classification for the five mixed central conductors with
 both axes occupied. For charge +2 the orientation is forced. -/
theorem classify {r s : ℕ} (a : Fin r → ℤ) (b : Fin s → ℤ)
    (hC : Conductors r s) (ha : 1 ≤ (active a).card) (hb : 1 ≤ (active b).card)
    (hL : weight a b ≤ 10) (hEven : weight a b % 2 = 0)
    (hQ : charge a b = 2 ∨ charge a b = 0) :
    ∃ A : ℤ, (∀ i, a i = 0 ∨ a i = A) ∧ (∀ j, b j = 0 ∨ b j = -A) ∧
      ((r=3 ∧ s=5 ∧ (active a).card=3 ∧ (active b).card=5 ∧ A= -1 ∧
        weight a b=8 ∧ charge a b=2) ∨
       (r=2 ∧ s=5 ∧ (active a).card=2 ∧ (active b).card=4 ∧ A=1 ∧
        weight a b=10 ∧ charge a b=2)) := by
  obtain ⟨A,hA,h1,h2⟩ := opposite_axes a b hC ha hb hL
  obtain ⟨hw,hq⟩ := weight_charge_of_axes a b A hA h1 h2
  have ha' : (active a).card ≤ r := by simpa using Finset.card_le_univ (active a)
  have hb' : (active b).card ≤ s := by simpa using Finset.card_le_univ (active b)
  have H := baseline_bound a b
  have hI := inventory r s (active a).card (active b).card hC
    (by exact_mod_cast ha) (by exact_mod_cast ha') (by exact_mod_cast hb) (by exact_mod_cast hb') (by omega)
  have hF := final_rows r s (active a).card (active b).card A hI hA
    (by rw [← hw]; exact hL) (by rw [← hw]; exact hEven) (by rw [← hq]; omega)
  refine ⟨A,h1,h2,?_⟩
  rcases hF with h|h
  · left
    obtain ⟨hr,hs,hu,hv,hA'⟩ := h
    have hr' : r=3 := by exact_mod_cast hr
    have hs' : s=5 := by exact_mod_cast hs
    have hu' : (active a).card=3 := by exact_mod_cast hu
    have hv' : (active b).card=5 := by exact_mod_cast hv
    rw [hr,hs,hu,hv] at hw hq
    norm_num [baseline] at hw hq
    have ha1 : A= -1 := by omega
    exact ⟨hr',hs',hu',hv',ha1,by rw [hw,ha1]; norm_num,by omega⟩
  · right
    obtain ⟨hr,hs,hu,hv,hA'⟩ := h
    have hr' : r=2 := by exact_mod_cast hr
    have hs' : s=5 := by exact_mod_cast hs
    have hu' : (active a).card=2 := by exact_mod_cast hu
    have hv' : (active b).card=4 := by exact_mod_cast hv
    rw [hr,hs,hu,hv] at hw hq
    norm_num [baseline] at hw hq
    have ha1 : A=1 := by omega
    exact ⟨hr',hs',hu',hv',ha1,by rw [hw,ha1]; norm_num,by omega⟩

end PathUAM.CentralMixed
#print axioms PathUAM.CentralMixed.baseline_bound
#print axioms PathUAM.CentralMixed.inventory
#print axioms PathUAM.CentralMixed.inventory_bounds
#print axioms PathUAM.CentralMixed.intersections_zero
#print axioms PathUAM.CentralMixed.opposite_axes
#print axioms PathUAM.CentralMixed.final_rows

#print axioms PathUAM.CentralMixed.weight_charge_of_axes
#print axioms PathUAM.CentralMixed.classify
