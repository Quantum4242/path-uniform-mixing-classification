import PathUAM.PathZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZCentral35Dilate

/-! DP I §3.4. A noncentral reflection orbit is measured by a single
full coset, rather than by half of a separately enumerated ambient array.
Transport its weight and charge to the actual 5×7 additive array. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.Noncentral35Transport
open OddCyclicLift ComponentDecomposition CosetArrayTransport BlockLocalization

/-- An arbitrary function on an odd cycle has one origin and two terms
for each spectral index. No reflection symmetry is required here. -/
theorem sum_pairs {G : Type*} [AddCommMonoid G] (m : ℕ)
    (f : Fin (2*m+1) → G) (h0 : f 0=0) :
    (∑ j, f j) = ∑ i : Fin m, (f (idx m (i,false))+f (idx m (i,true))) := by
  classical
  let S : Finset (Fin (2*m+1)) := Finset.univ.erase 0
  have hs : S = Finset.univ.image (idx m) := by
    ext j
    constructor
    · intro hj
      have hn : j ≠ 0 := (Finset.mem_erase.mp hj).1
      obtain ⟨x,hx⟩ := idx_surj_nonzero m j (fun hz => hn (Fin.ext hz))
      exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,hx⟩
    · intro hj
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_erase.mpr ⟨fun hz => idx_nonzero m x (congrArg Fin.val hz),Finset.mem_univ _⟩
  have hu : (∑ j ∈ S, f j)+f 0=∑ j, f j :=
    Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin (2*m+1)))
  rw [h0,add_zero,hs,Finset.sum_image (fun _ _ _ _ h => idx_injective m h),Fintype.sum_prod_type] at hu
  simpa [Fintype.sum_bool,add_comm] using hu.symm

/-- The positive representative of a noncentral reflection orbit is hit
exactly once among each pair of opposite exponents. -/
theorem select_pair {G : Type*} [AddCommMonoid G] (n g d x y r : ℕ)
    (hg : 0<g) (hn : n=g*d) (hxy : x+y=n) (hr : 0<r) (hR : 2*r<g) (z : G) :
    (if x%g=r then z else 0)+(if y%g=r then z else 0)=
      if fold g x=r then z else 0 := by
  have hx := Nat.mod_lt x hg
  have hy := Nat.mod_lt y hg
  have hz : (x%g+y%g)%g=0 := by
    rw [← Nat.add_mod,hxy,hn]
    simp
  obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero hz
  have hkl : k<2 := by
    by_contra! hh
    have h : g * 2 ≤ g * k := Nat.mul_le_mul_left g hh
    omega
  have hs : x%g+y%g=0 ∨ x%g+y%g=g := by
    have h : k=0 ∨ k=1 := by omega
    rcases h with rfl|rfl
    · left; simpa using hk
    · right; simpa using hk
  rcases hs with hs|hs
  · have h1 : x%g=0 := by omega
    have h2 : y%g=0 := by omega
    have hnz : 0≠r := by omega
    simp [h1,h2,fold,hnz]
  · have he : g-x%g=y%g := by omega
    unfold fold
    rw [he]
    by_cases h : x%g≤y%g
    · rw [min_eq_left h]
      have hn : y%g≠r := by intro h'; omega
      simp [hn]
    · rw [min_eq_right (by omega)]
      have hn : x%g≠r := by intro h'; omega
      simp [hn]

/-- A single noncentral residue carries exactly the statistics of the
spectral component on the corresponding reflection orbit. -/
theorem coset_component_stat {G : Type*} [AddCommMonoid G] (m g d r : ℕ)
    (hg : 0<g) (hn : 2*m+1=g*d) (hr : 0<r) (hR : 2*r<g)
    (c : Fin m → ℤ) (F : ℤ → G) (hF : F 0=0) :
    (∑ j : Fin (2*m+1), if j.val%g=r then F (lift m c j) else 0)=
      ∑ i : Fin m, F (component m g r c i) := by
  have h0 : (if (0 : Fin (2*m+1)).val%g=r then F (lift m c 0) else 0)=0 := by
    simp [lift_zero,hF]
  rw [sum_pairs m _ h0]
  apply Finset.sum_congr rfl
  intro i _
  simp only [lift_idx]
  change (if (i.val+1)%g=r then F (c i) else 0)+
      (if (2*m+1-(i.val+1))%g=r then F (c i) else 0)=F (component m g r c i)
  rw [select_pair (2*m+1) g d (i.val+1) (2*m+1-(i.val+1)) r hg hn (by have := i.isLt; omega) hr hR]
  by_cases h : fold g (i.val+1)=r <;> simp [component,h,hF]

/-- The actual localized component admits an additive array together
with exact transport of every zero-preserving integer statistic. -/
theorem array_and_stats (m g r : ℕ) (hn : 2*m+1=g*35) (hr : 0<r) (hR : 2*r<g)
    (c : Fin m → ℤ)
    (hz : (∑ j ∈ support m c, if j.val%g=r then term m c j else 0)=0) :
    ∃ a : Fin 5 → ℤ, ∃ b : Fin 7 → ℤ,
      (∀ i j, lift m c (embed (2*m+1) g (5*7) r hn (by omega)
        (ResidueCoordinates.index 5 7 (i,j)))=a i+b j) ∧
      ∀ F : ℤ → ℤ, F 0=0 →
        (∑ i : Fin m, F (component m g r c i))=∑ i : Fin 5, ∑ j : Fin 7, F (a i+b j) := by
  have hg : 0<g := by omega
  have hrr : r<g := by omega
  have hroot : IsPrimitiveRoot (root m) (2*m+1) := Complex.isPrimitiveRoot_exp _ (by omega)
  have hw : IsPrimitiveRoot ((root m)^g) (5*7) := IsPrimitiveRoot.pow (by omega) hroot hn
  obtain ⟨a,b,hA⟩ := additive_coset m c g 5 7 r (by decide) (by decide) (by decide) hn hrr hw hz
  refine ⟨a,b,hA,?_⟩
  intro F hF
  rw [← coset_component_stat m g 35 r hg hn hr hR c F hF,
      statistic_coset m c g 5 7 r (by decide) hn hrr F]
  simp only [hA]

/-- Weight and charge in the manuscript are exactly the transported
spectral weight and charge; no auxiliary scaling is left over. -/
theorem weight_charge_array (m g r : ℕ) (c : Fin m → ℤ)
    (a : Fin 5 → ℤ) (b : Fin 7 → ℤ)
    (hstat : ∀ F : ℤ → ℤ, F 0=0 →
      (∑ i : Fin m, F (component m g r c i))=∑ i : Fin 5, ∑ j : Fin 7, F (a i+b j)) :
    ((OddMoments.weight (component m g r c) : ℕ) : ℤ)=Noncentral35.weight a b ∧
    FreeMoments.charge (component m g r c)=Noncentral35.charge a b := by
  let v := component m g r c
  have hw : (OddMoments.weight v : ℤ)=∑ i, |v i| := by
    unfold OddMoments.weight
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0≤v i
    · rw [abs_of_nonneg hi]
      exact Int.natAbs_of_nonneg hi
    · have hi' : v i≤0 := by omega
      rw [abs_of_nonpos hi']
      exact Int.ofNat_natAbs_of_nonpos hi'
  constructor
  · change (OddMoments.weight v : ℤ)=Noncentral35.weight a b
    rw [hw,hstat (fun z => |z|) (by norm_num)]
    unfold Noncentral35.weight Noncentral35.columnCost
    exact Finset.sum_comm
  · unfold FreeMoments.charge Noncentral35.charge
    have h := hstat id rfl
    simp only [id_eq] at h
    exact h.trans Finset.sum_comm

/-- A noncentral component of positive weight at most five is a single
unit 5-cycle, with the precise ambient coefficient formula on its coset. -/
theorem actual_short (m g r : ℕ) (hn : 2*m+1=g*35) (hr : 0<r) (hR : 2*r<g)
    (c : Fin m → ℤ)
    (hz : (∑ j ∈ support m c, if j.val%g=r then term m c j else 0)=0)
    (hp : 0<OddMoments.weight (component m g r c))
    (hb : OddMoments.weight (component m g r c)≤5) :
    ∃ j0 : Fin 7, ∃ A : ℤ, (A=1 ∨ A= -1) ∧
      OddMoments.weight (component m g r c)=5 ∧ FreeMoments.charge (component m g r c)=5*A ∧
      ∀ i j, lift m c (embed (2*m+1) g (5*7) r hn (by omega)
        (ResidueCoordinates.index 5 7 (i,j)))=if j=j0 then A else 0 := by
  obtain ⟨a,b,hA,hstat⟩ := array_and_stats m g r hn hr hR c hz
  obtain ⟨hw,hq⟩ := weight_charge_array m g r c a b hstat
  obtain ⟨j0,A,hsg,hW,hQ,hshape⟩ := Component35Short.noncentral_short a b (by omega) (by omega)
  exact ⟨j0,A,hsg,by omega,hq.trans hQ,fun i j => (hA i j).trans (hshape i j)⟩

/-- If the actual noncentral array has two nonconstant axes, the oriented
charge +2 case is exactly the manuscript's Type IV rectangle. -/
theorem actual_mixed (m g r : ℕ) (hn : 2*m+1=g*35) (hr : 0<r) (hR : 2*r<g)
    (c : Fin m → ℤ) (a : Fin 5 → ℤ) (b : Fin 7 → ℤ)
    (hA : ∀ i j, lift m c (embed (2*m+1) g (5*7) r hn (by omega)
      (ResidueCoordinates.index 5 7 (i,j)))=a i+b j)
    (ha : ∃ i k, a i≠a k) (hb : ∃ j l, b j≠b l)
    (hL : OddMoments.weight (component m g r c)≤10)
    (hQ : FreeMoments.charge (component m g r c)=2) :
    ∃ i0 : Fin 5, ∃ j1 : Fin 7, ∀ i j,
      lift m c (embed (2*m+1) g (5*7) r hn (by omega)
        (ResidueCoordinates.index 5 7 (i,j)))=(if i=i0 then 1 else 0)-(if j=j1 then 1 else 0) := by
  have hstat (F : ℤ → ℤ) (hF : F 0=0) :
      (∑ i : Fin m, F (component m g r c i))=∑ i : Fin 5, ∑ j : Fin 7, F (a i+b j) := by
    rw [← coset_component_stat m g 35 r (by omega) hn hr hR c F hF,
        statistic_coset m c g 5 7 r (by decide) hn (by omega) F]
    simp only [hA]
  obtain ⟨hw,hq⟩ := weight_charge_array m g r c a b hstat
  obtain ⟨i0,j1,hshape⟩ := Noncentral35.positive_shape a b ha hb (by omega) (by omega)
  exact ⟨i0,j1,fun i j => (hA i j).trans (hshape i j)⟩

end PathUAM.Noncentral35Transport

#print axioms PathUAM.Noncentral35Transport.sum_pairs
#print axioms PathUAM.Noncentral35Transport.select_pair
#print axioms PathUAM.Noncentral35Transport.coset_component_stat
#print axioms PathUAM.Noncentral35Transport.array_and_stats
#print axioms PathUAM.Noncentral35Transport.weight_charge_array
#print axioms PathUAM.Noncentral35Transport.actual_short
#print axioms PathUAM.Noncentral35Transport.actual_mixed
