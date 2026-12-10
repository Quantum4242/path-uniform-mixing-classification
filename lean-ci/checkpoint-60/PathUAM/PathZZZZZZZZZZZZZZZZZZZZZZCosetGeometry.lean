import PathUAM.PathZZZZZZZZZZZZZZZZZZZZZPureCycles
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Prime.Basic

/-! DP I §3.2–3.5: coset geometry in actual exponent coordinates.
The cardinality arguments work for arbitrary supports inside cosets, without
requiring the chosen decomposition to be invariant under inversion. -/
namespace PathUAM.CosetGeometry

/-- A normalized exponent is in the indicated residue class. -/
theorem residue_of_normal (g r t : ℕ) (hr : r < g) :
    (r+g*t) % g = r := by
  rw [Nat.add_mod]
  simp [Nat.mod_eq_of_lt hr]

/-- Two exponents in one coset have a difference divisible by its step. -/
private theorem difference_dvd (g x y : ℕ) (h : x % g = y % g) :
    g ∣ x-y := by
  have hx := Nat.div_add_mod x g
  have hy := Nat.div_add_mod y g
  refine ⟨x/g-y/g, ?_⟩
  rw [Nat.mul_sub]
  omega

/-- Different prime-order cosets of the same cyclic group meet in at most
one exponent. This includes the possibility that either support is partial. -/
theorem distinct_prime_intersection (n g h p r x y : ℕ)
    (hn : 0 < n) (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (hng : n = g*p) (hnh : n = h*r)
    (hx : x < n) (hy : y < n)
    (hg : x % g = y % g) (hh : x % h = y % h) : x = y := by
  have no_lt (u v : ℕ) (hu : u < n) (hv : v < n) (hlt : v < u)
      (hgu : u % g = v % g) (hhu : u % h = v % h) : False := by
    obtain ⟨a,ha⟩ := difference_dvd g u v hgu
    obtain ⟨b,hb⟩ := difference_dvd h u v hhu
    have hdpos : 0 < u-v := by omega
    have hdlt : u-v < n := by omega
    have hap : a < p := by
      by_contra! hpa
      have hle := Nat.mul_le_mul_left g hpa
      rw [← hng, ← ha] at hle
      omega
    have ha0 : 0 < a := by
      by_contra! hz
      have hz' : a = 0 := by omega
      simp [hz'] at ha
      omega
    have heqa : (u-v)*p = n*a := by rw [ha,hng]; ring
    have heqb : (u-v)*r = n*b := by rw [hb,hnh]; ring
    have heq : n*(a*r) = n*(b*p) := calc
      n*(a*r) = ((u-v)*p)*r := by rw [← mul_assoc, ← heqa]
      _ = ((u-v)*r)*p := by ring
      _ = n*(b*p) := by rw [heqb, mul_assoc]
    have he : a*r = b*p := mul_left_cancel₀ (Nat.ne_of_gt hn) heq
    have hd : p ∣ a*r := by
      refine ⟨b, ?_⟩
      rw [he, mul_comm b p]
    rcases hp.dvd_mul.mp hd with hd | hd
    · have hle := Nat.le_of_dvd ha0 hd
      omega
    · have he' : p = 1 ∨ p = r := (Nat.dvd_prime hr).mp hd
      rcases he' with he' | he'
      · exact hp.ne_one he'
      · exact hpr he'
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact False.elim (no_lt y x hy hx hxy hg.symm hh.symm)
  · exact hxy
  · exact False.elim (no_lt x y hx hy hxy hg hh)

/-- Same-order complete prime cosets that meet are equal. -/
theorem same_step_cosets {I : Type*} [DecidableEq I]
    (S C D : Finset I) (e : I → ℕ) (g r t : ℕ)
    (hC : ∀ x, x ∈ C ↔ x ∈ S ∧ e x % g = r)
    (hD : ∀ x, x ∈ D ↔ x ∈ S ∧ e x % g = t)
    (x : I) (hx : x ∈ C) (hy : x ∈ D) : C = D := by
  have he : r = t := ((hC x).mp hx).2.symm.trans ((hD x).mp hy).2
  ext y
  exact (hC y).trans (by rw [he]; exact (hD y).symm)

/-- An odd cyclic coset containing a reflected pair is central. -/
theorem center_of_pair (n g d r x y : ℕ) (hn : n % 2 = 1)
    (hnd : n = g*d) (hr : r < g)
    (hx : x % g = r) (hy : y % g = r) (hxy : x+y = n) : r = 0 := by
  have hodd : g % 2 = 1 := by
    have h := hn
    rw [hnd,Nat.mul_mod] at h
    by_contra hne
    have hg0 : g % 2 = 0 := by omega
    simp [hg0] at h
  have hdiv : (x+y) % g = 0 := by rw [hxy,hnd]; simp
  rw [Nat.add_mod,hx,hy] at hdiv
  obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero hdiv
  have hklt : k < 2 := by
    by_contra h
    have hle := Nat.mul_le_mul_left g (show 2 ≤ k by omega)
    omega
  have hk01 : k = 0 ∨ k = 1 := by omega
  rcases hk01 with h0 | h1
  · simp [h0] at hk; omega
  · simp [h1] at hk; omega

/-- Localization at a larger subgroup: when its step divides the step of
one block, that entire block has a constant larger-subgroup label. -/
theorem residue_coarsens {I : Type*} (s : Finset I) (e : I → ℕ)
    (g h r : ℕ) (hd : h ∣ g)
    (he : ∀ i ∈ s, e i % g = r) :
    ∀ i ∈ s, e i % h = r % h := by
  intro i hi
  rw [← he i hi, Nat.mod_mod_of_dvd _ hd]

/-- If a minimal block occupies more than half of the root budget, its
reflected support must meet it. It follows that its coset is central. -/
theorem large_block_central {I : Type*} [DecidableEq I]
    (S C : Finset I) (e : I → ℕ) (τ : I → I)
    (n g d r : ℕ) (hn : n % 2 = 1) (hnd : n = g*d) (hr : r < g)
    (hinv : Function.Involutive τ) (hcl : ∀ i ∈ S, τ i ∈ S)
    (href : ∀ i ∈ S, e i + e (τ i) = n)
    (hC : C ⊆ S) (hres : ∀ i ∈ C, e i % g = r)
    (hsize : S.card ≤ 20) (hbig : 11 ≤ C.card) : r = 0 := by
  classical
  have hR : C.image τ ⊆ S := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact hcl j (hC hj)
  have hrc : (C.image τ).card = C.card :=
    Finset.card_image_of_injOn (fun _ _ _ _ he => hinv.injective he)
  by_contra hne
  have hd : Disjoint C (C.image τ) := by
    rw [Finset.disjoint_left]
    intro i hi hir
    obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp hir
    have he := href j (hC hj)
    rw [hji] at he
    exact hne (center_of_pair n g d r (e j) (e i) hn hnd hr (hres j hj) (hres i hi) he)
  have hU : C ∪ C.image τ ⊆ S := by
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact hC hi
    · exact hR hi
  have hc := Finset.card_le_card hU
  rw [Finset.card_union_of_disjoint hd,hrc] at hc
  omega

/-- A central mixed block of size >=14 cannot coexist with a noncentral
block of size >=5 in the same residue geometry. The reflection of the
second block stays outside the central coset and is disjoint from itself. -/
theorem noncentral_remainder_impossible {I : Type*} [DecidableEq I]
    (S C D : Finset I) (e : I → ℕ) (τ : I → I)
    (n g d r : ℕ) (hn : n % 2 = 1) (hnd : n = g*d) (hr : r < g) (hr0 : r ≠ 0)
    (hinv : Function.Involutive τ) (hcl : ∀ i ∈ S, τ i ∈ S)
    (href : ∀ i ∈ S, e i + e (τ i) = n)
    (hC : C ⊆ S) (hD : D ⊆ S)
    (hc : ∀ i ∈ C, e i % g = 0) (hd : ∀ i ∈ D, e i % g = r)
    (hsize : S.card ≤ 20) (hbig : 14 ≤ C.card) (hsmall : 5 ≤ D.card) : False := by
  classical
  have hR : D.image τ ⊆ S := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact hcl j (hD hj)
  have hrc : (D.image τ).card = D.card :=
    Finset.card_image_of_injOn (fun _ _ _ _ he => hinv.injective he)
  have hDD : Disjoint D (D.image τ) := by
    rw [Finset.disjoint_left]
    intro i hi hir
    obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp hir
    have he := href j (hD hj)
    rw [hji] at he
    exact hr0 (center_of_pair n g d r (e j) (e i) hn hnd hr (hd j hj) (hd i hi) he)
  have hCD : Disjoint C (D ∪ D.image τ) := by
    rw [Finset.disjoint_left]
    intro i hi hui
    rcases Finset.mem_union.mp hui with hj | hj
    · exact hr0 ((hd i hj).symm.trans (hc i hi))
    · obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp hj
      have he := href j (hD hj)
      rw [hji] at he
      have hmod : (e j + e i) % g = 0 := by rw [he,hnd]; simp
      rw [Nat.add_mod,hd j hj,hc i hi,add_zero,Nat.mod_eq_of_lt hr] at hmod
      exact hr0 hmod
  have hU : C ∪ (D ∪ D.image τ) ⊆ S := by
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact hC hi
    · rcases Finset.mem_union.mp hi with hi | hi
      · exact hD hi
      · exact hR hi
  have hcard := Finset.card_le_card hU
  rw [Finset.card_union_of_disjoint hCD,Finset.card_union_of_disjoint hDD,hrc] at hcard
  omega

#print axioms residue_of_normal
#print axioms distinct_prime_intersection
#print axioms same_step_cosets
#print axioms center_of_pair
#print axioms residue_coarsens
#print axioms large_block_central
#print axioms noncentral_remainder_impossible
end PathUAM.CosetGeometry
