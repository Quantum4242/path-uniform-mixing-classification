import PathUAM.PathZZRelationTransport
import PathUAM.PathPrimeCycle
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! DP I §3.2. Prime blocks fill their normalized coset with a constant
coefficient. A finite covering argument forces reflected blocks to have
partners once the geometric intersection hypotheses have been established.
The remaining arithmetic identifies the only admissible pair weights. -/
namespace PathUAM.PureCycles
open scoped BigOperators
open PathUAM.Localization

/-- In normalized prime coordinates the original support is the full
prime cycle, with the same nonzero coefficient at all positions. -/
theorem prime_block_full {I L : Type*} [DecidableEq I] [Field L] [CharZero L]
    (p : ℕ) (hp : p.Prime) {w : L} (hw : IsPrimitiveRoot w p)
    (s : Finset I) (a : I → ℤ) (E : I → ℕ)
    (hbound : ∀ i ∈ s, E i < p)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, E i = E j → i = j)
    (ha : ∀ i ∈ s, a i ≠ 0)
    (hm : MinimalZero (fun i => (a i : L) * w^E i) s) :
    s.card = p ∧ ∃ A : ℤ, A ≠ 0 ∧ (∀ i ∈ s, a i = A) ∧
      ∀ j : Fin p, ∃ i ∈ s, E i = j.val := by
  classical
  obtain ⟨c,S,hcard,hout,hmS,hrep⟩ := PathUAM.RelationTransport.cyclic_array p
    hp.pos w s a E hbound hinj hm
  have hz : (∑ t : Fin p, (c t : L) * w^t.val) = 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by simp [hout i hi])]
    exact hmS.2.1
  have hc := (IsPrimitiveRoot.sum_eq_zero_iff_forall_eq_int hp hw c).mp hz
  obtain ⟨i,hi⟩ := hm.1
  obtain ⟨x,hx,_,hcx⟩ := hrep i hi
  have hn : c x ≠ 0 := by rw [hcx]; exact ha i hi
  have hS : S = Finset.univ := by
    ext t
    simp only [Finset.mem_univ, iff_true]
    by_contra ht
    exact hn ((hc x t).trans (hout t ht))
  have hs : s.card = p := by
    rw [hS] at hcard
    simpa using hcard.symm
  let F (i : I) : Fin p := ⟨E i % p, Nat.mod_lt _ hp.pos⟩
  have hF (i : I) (hi : i ∈ s) : (F i).val = E i := Nat.mod_eq_of_lt (hbound i hi)
  have hFi : ∀ i ∈ s, ∀ j ∈ s, F i = F j → i = j := by
    intro i hi j hj h
    apply hinj i hi j hj
    exact (hF i hi).symm.trans ((congrArg Fin.val h).trans (hF j hj))
  have himage : (s.image F).card = p := by
    rw [Finset.card_image_of_injOn hFi, hs]
  have hU : s.image F = Finset.univ := by
    by_contra h
    have hlt : s.image F ⊂ (Finset.univ : Finset (Fin p)) :=
      lt_of_le_of_ne (Finset.subset_univ _) h
    have hltc := Finset.card_lt_card hlt
    rw [himage] at hltc
    simpa using hltc
  refine ⟨hs,c x,hn,?_,?_⟩
  · intro j hj
    obtain ⟨y,hy,_,hcy⟩ := hrep j hj
    exact hcy.symm.trans (hc y x)
  · intro j
    have hj : j ∈ s.image F := by rw [hU]; exact Finset.mem_univ _
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hj
    exact ⟨i,hi,(hF i hi).symm.trans (congrArg Fin.val he)⟩

/-- A reflected cycle with at least five positions cannot be covered by
at most four blocks if each of those blocks meets it in at most one
position. The labels need not form an inversion-invariant decomposition. -/
theorem partner_of_cover {I J : Type*} [DecidableEq I] [DecidableEq J]
    (R : Finset I) (B : J → Finset I) (labels : Finset J) (label : I → J)
    (hR : 5 ≤ R.card) (hlabels : labels.card ≤ 4)
    (hcover : ∀ x ∈ R, label x ∈ labels ∧ x ∈ B (label x))
    (hinter : ∀ j ∈ labels, R ≠ B j →
      ∀ x ∈ R, ∀ y ∈ R, x ∈ B j → y ∈ B j → x = y) :
    ∃ j ∈ labels, R = B j := by
  classical
  by_contra h
  push_neg at h
  have hi : ∀ x ∈ R, ∀ y ∈ R, label x = label y → x = y := by
    intro x hx y hy he
    obtain ⟨hj,hxj⟩ := hcover x hx
    have hyj := (hcover y hy).2
    rw [← he] at hyj
    exact hinter (label x) hj (h _ hj) x hx y hy hxj hyj
  have hsub : R.image label ⊆ labels := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj
    exact (hcover x hx).1
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hi] at hc
  omega

/-- Two different odd-order inverse cosets cannot share a representative
when the common residue and its inverse are distinct. This formulation
works with the integer exponents used by the reduced-conductor normal form. -/
theorem opposite_cosets_disjoint {I : Type*} [DecidableEq I]
    (g r r' : ℕ) (e : I → ℕ) (C D : Finset I)
    (hne : r ≠ r') (hC : ∀ x ∈ C, e x % g = r)
    (hD : ∀ x ∈ D, e x % g = r') : Disjoint C D := by
  rw [Finset.disjoint_left]
  intro x hx hy
  exact hne ((hC x hx).symm.trans (hD x hy))

/-- At most two inverse pairs can occur in the ten-unit spectral budget. -/
theorem at_most_two_pairs {I : Type*} [DecidableEq I]
    (s : Finset I) (w : I → ℤ) (hw : ∀ i ∈ s, 5 ≤ w i)
    (hb : ∑ i ∈ s, w i ≤ 10) : s.card ≤ 2 := by
  have h : (∑ i ∈ s, (5 : ℤ)) ≤ ∑ i ∈ s, w i := Finset.sum_le_sum hw
  simp only [Finset.sum_const, nsmul_eq_mul] at h
  omega

private theorem abs_one_le {A : ℤ} (hA : A ≠ 0) : 1 ≤ |A| := by
  have h := abs_pos.mpr hA
  omega

private theorem pair_weight_floor (p A : ℤ) (hp : 5 ≤ p) (hA : A ≠ 0) :
    5 ≤ p * |A| := by
  have h := mul_le_mul_of_nonneg_left (abs_one_le hA) (show 0 ≤ p by omega)
  rw [mul_one] at h
  omega

/-- A lone inverse pair cannot have charge 0 or ±2. -/
theorem single_pair_impossible (p A : ℤ) (hp : 5 ≤ p) (hA : A ≠ 0)
    (hQ : |p*A| ≤ 2) : False := by
  rw [abs_mul,abs_of_nonneg (show 0 ≤ p by omega)] at hQ
  have h := pair_weight_floor p A hp hA
  omega

private theorem weight_five (p A : ℤ) (hp : 5 ≤ p) (hA : A ≠ 0)
    (h : p*|A| ≤ 5) : p = 5 ∧ |A| = 1 := by
  have h₁ := mul_le_mul_of_nonneg_left (abs_one_le hA) (show 0 ≤ p by omega)
  rw [mul_one] at h₁
  have hp' : p = 5 := by omega
  subst p
  exact ⟨rfl,by have h₂ := abs_one_le hA; omega⟩

/-- The two admissible nonzero inverse pairs must be 5-cycles with
opposite unit coefficients. No primality assumption beyond the floor
of five is needed in this arithmetic step. -/
theorem two_pairs_typeI (p r A B : ℤ) (hp : 5 ≤ p) (hr : 5 ≤ r)
    (hA : A ≠ 0) (hB : B ≠ 0)
    (hL : p*|A|+r*|B| ≤ 10) (hQ : |p*A+r*B| ≤ 2) :
    p = 5 ∧ r = 5 ∧ ((A = 1 ∧ B = -1) ∨ (A = -1 ∧ B = 1)) := by
  have ha := pair_weight_floor p A hp hA
  have hb := pair_weight_floor r B hr hB
  obtain ⟨hp',hA'⟩ := weight_five p A hp hA (by omega)
  obtain ⟨hr',hB'⟩ := weight_five r B hr hB (by omega)
  subst p
  subst r
  refine ⟨rfl,rfl,?_⟩
  have hA'' : A = 1 ∨ A = -1 := by
    by_cases h : 0 ≤ A
    · rw [abs_of_nonneg h] at hA'; omega
    · rw [abs_of_nonpos (by omega : A ≤ 0)] at hA'; omega
  have hB'' : B = 1 ∨ B = -1 := by
    by_cases h : 0 ≤ B
    · rw [abs_of_nonneg h] at hB'; omega
    · rw [abs_of_nonpos (by omega : B ≤ 0)] at hB'; omega
  rcases hA'' with ha | ha
  · rcases hB'' with hb | hb
    · exfalso
      norm_num [ha, hb] at hQ
    · exact Or.inl ⟨ha, hb⟩
  · rcases hB'' with hb | hb
    · exact Or.inr ⟨ha, hb⟩
    · exfalso
      norm_num [ha, hb] at hQ

/-- Ordered distinct pairs of 5-cosets obey the scalar Type I count
once the number P of inverse coset pairs satisfies 5P ≤ m. -/
theorem typeI_count_bound (P m : ℕ) (h : 5*P ≤ m) :
    25*(P*(P-1)) ≤ m*m := by
  calc
    25*(P*(P-1)) ≤ 25*(P*P) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    _ = (5*P)*(5*P) := by ring
    _ ≤ m*m := Nat.mul_le_mul h h

#print axioms prime_block_full
#print axioms partner_of_cover
#print axioms opposite_cosets_disjoint
#print axioms at_most_two_pairs
#print axioms single_pair_impossible
#print axioms two_pairs_typeI
#print axioms typeI_count_bound
end PathUAM.PureCycles
