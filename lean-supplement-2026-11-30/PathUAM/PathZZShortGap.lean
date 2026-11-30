import PathUAM.PathZZRelationTransport
import PathUAM.PathPrimeCycle
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The spectral short-relation gap (odd order, 3-free)

Part I §3.1 of the candidate paper. A short minimal relation must be
an entire prime cycle: squarefree reduction and the two-prime bound
exclude composite conductors. Two such cycles do not fit in eight
positions. Thus a nonempty even support cannot vanish. The last theorem
applies this directly to the paired cosine spectrum, not a formal
assumption of character independence.
-/
namespace PathUAM.ShortGap
open scoped BigOperators
open PathUAM.Localization

set_option maxHeartbeats 4000000

/-- A nonzero minimal relation at an order with no prime factor below
five, using at most eight distinct roots, occupies five or seven roots. -/
theorem minimal_small_card {I L : Type*} [DecidableEq I] [Field L] [CharZero L]
    (n : ℕ) [NeZero n] {w : L} (hw : IsPrimitiveRoot w n)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ n → 5 ≤ p)
    (s : Finset I) (a : I → ℤ) (e : I → ℕ)
    (hbound : ∀ i ∈ s, e i < n)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j)
    (ha : ∀ i ∈ s, a i ≠ 0)
    (hm : MinimalZero (fun i => (a i : L) * w^e i) s)
    (hb : s.card ≤ 8) : s.card = 5 ∨ s.card = 7 := by
  classical
  let aQ : I → ℚ := fun i => (a i : ℚ)
  have hmQ : MinimalZero (fun i => (aQ i : L) * w^e i) s := by
    simpa only [aQ, Rat.cast_intCast] using hm
  have hnz : ∀ i ∈ s, (aQ i : L) * w^e i ≠ 0 := by
    intro i hi
    rw [show (aQ i : L) = (a i : L) by simp [aQ]]
    exact mul_ne_zero (by simpa using ha i hi) (pow_ne_zero _ (hw.ne_zero (NeZero.ne n)))
  obtain ⟨d,g,r,E,hd,hnd,_,hsq,_,hEb,hEi,hwg,hm',hred⟩ :=
    ReducedConductor.minimal_squarefree_coset n hw s aQ e hmQ hbound hinj hnz
  have hdn : d ∣ n := by rw [hnd]; exact dvd_mul_left d g
  have hdprime : d.Prime := by
    by_contra hnp
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
    have hpdCopy := hpd
    obtain ⟨k,hdk⟩ := hpdCopy
    have hk : k ≠ 1 := by
      intro hk1
      have he : d = p := by simpa [hk1] using hdk
      apply hnp
      rw [he]
      exact hp
    obtain ⟨q,hq,hqk⟩ := Nat.exists_prime_and_dvd hk
    have hqd : q ∣ d := hqk.trans (by rw [hdk]; exact dvd_mul_left k p)
    have hpq : p ≠ q := by
      intro he
      subst q
      obtain ⟨l,hkl⟩ := hqk
      have hpp : p*p ∣ d := by
        refine ⟨l, ?_⟩
        rw [hdk,hkl,mul_assoc]
      exact (Nat.squarefree_iff_prime_squarefree.mp hsq p hp) hpp
    have hp5 := hprime p hp (hpd.trans hdn)
    have hq5 := hprime q hq (hqd.trans hdn)
    have h := CyclicBudget.pair_of_divisors d hsq hwg s aQ E hm' hred p q hp hq hpq hpd hqd
    omega
  have hd5 := hprime d hdprime hdn
  have hmZ : MinimalZero (fun i => (a i : L) * (w^g)^E i) s := by
    simpa only [aQ, Rat.cast_intCast] using hm'
  obtain ⟨c,S,hcard,hout,hmS,hrep⟩ := RelationTransport.cyclic_array d
    (by omega) (w^g) s a E hEb hEi hmZ
  have hz : (∑ t : Fin d, (c t : L) * (w^g)^t.val) = 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by simp [hout i hi])]
    exact hmS.2.1
  have hcst := (IsPrimitiveRoot.sum_eq_zero_iff_forall_eq_int hdprime hwg c).mp hz
  obtain ⟨i,hi⟩ := hm.1
  obtain ⟨x,hx,_,hcx⟩ := hrep i hi
  have hcxnz : c x ≠ 0 := by rw [hcx]; exact ha i hi
  have hS : S = Finset.univ := by
    ext t
    simp only [Finset.mem_univ, iff_true]
    by_contra ht
    exact hcxnz ((hcst x t).trans (hout t ht))
  have hcardd : s.card = d := by
    rw [hS] at hcard
    simpa using hcard.symm
  have hcases : d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by omega
  rcases hcases with h | h | h | h
  · omega
  · rw [h] at hdprime; norm_num at hdprime
  · omega
  · rw [h] at hdprime; norm_num at hdprime

/-- A decomposed zero sum of at most eight terms is either empty or has
five or seven terms, provided every minimal block has that cardinality.
No invariance of the chosen decomposition is needed. -/
private theorem small_decomposition {I G : Type*} [DecidableEq I] [AddCommGroup G]
    (f : I → G) (s : Finset I) (h : Decomposition f s)
    (hb : s.card ≤ 8)
    (hmin : ∀ t : Finset I, t ⊆ s → MinimalZero f t → t.card = 5 ∨ t.card = 7) :
    s.card = 0 ∨ s.card = 5 ∨ s.card = 7 := by
  revert hb hmin
  induction h with
  | empty => intro _ _; simp
  | leaf t ht =>
      intro _ hmin
      exact Or.inr (hmin t (fun _ hi => hi) ht)
  | join a b hd ha hb iha ihb =>
      intro hbudget hmin
      have hc := Finset.card_union_of_disjoint hd
      have hca : a.card ≤ 8 := by omega
      have hcb : b.card ≤ 8 := by omega
      have hma : ∀ t : Finset I, t ⊆ a → MinimalZero f t → t.card = 5 ∨ t.card = 7 := by
        intro t ht hz
        exact hmin t (fun i hi => Finset.mem_union.mpr (Or.inl (ht hi))) hz
      have hmb : ∀ t : Finset I, t ⊆ b → MinimalZero f t → t.card = 5 ∨ t.card = 7 := by
        intro t ht hz
        exact hmin t (fun i hi => Finset.mem_union.mpr (Or.inr (ht hi))) hz
      have hA := iha hca hma
      have hB := ihb hcb hmb
      omega

/-- A nonempty even support of at most eight distinct nonzero integer
root terms cannot vanish if every prime divisor of the root order is
at least five. This is the numerical gap in Part I §3.1. -/
theorem even_short_zero_impossible {I L : Type*} [DecidableEq I] [Field L] [CharZero L]
    (n : ℕ) [NeZero n] {w : L} (hw : IsPrimitiveRoot w n)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ n → 5 ≤ p)
    (s : Finset I) (a : I → ℤ) (e : I → ℕ)
    (hbound : ∀ i ∈ s, e i < n)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j)
    (ha : ∀ i ∈ s, a i ≠ 0)
    (hs : s.Nonempty) (heven : s.card % 2 = 0) (hb : s.card ≤ 8) :
    (∑ i ∈ s, (a i : L) * w^e i) ≠ 0 := by
  intro hz
  let f : I → L := fun i => (a i : L) * w^e i
  have hmin : ∀ t : Finset I, t ⊆ s → MinimalZero f t → t.card = 5 ∨ t.card = 7 := by
    intro t ht hm
    exact minimal_small_card n hw hprime t a e
      (fun i hi => hbound i (ht hi)) (fun i hi j hj => hinj i (ht hi) j (ht hj))
      (fun i hi => ha i (ht hi)) hm (le_trans (Finset.card_le_card ht) hb)
  have hd := decomposition_exists f s hz
  have hc := small_decomposition f s hd hb hmin
  have hp := hs.card_pos
  omega

/-- For a modulus not divisible by 2 or 3, every prime divisor is at
least five. -/
private theorem prime_floor (n : ℕ) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n)
    (p : ℕ) (hp : p.Prime) (hd : p ∣ n) : 5 ≤ p := by
  by_contra h
  have hp2 := hp.two_le
  have hc : p = 2 ∨ p = 3 ∨ p = 4 := by omega
  rcases hc with rfl | rfl | rfl
  · exact h2 hd
  · exact h3 hd
  · norm_num at hp

/-- The actual odd-order paired-root spectrum has no nonzero integral
relation of l1 length at most four. Here the i-th mode is represented
by w^(i+1) + w^(n-(i+1)), with n = 2m+1. This is the root-of-unity
form of 2 cos(2π(i+1)/n); no independence assumption is used. -/
theorem odd_spectral_gap {L : Type*} [Field L] [CharZero L]
    (m : ℕ) {w : L} (hw : IsPrimitiveRoot w (2*m+1))
    (h3 : ¬ 3 ∣ (2*m+1)) (c : Fin m → ℤ)
    (hb : (∑ i, (c i).natAbs) ≤ 4)
    (hz : (∑ i : Fin m, (c i : L) *
      (w^(i.val+1) + w^(2*m+1-(i.val+1)))) = 0) :
    ∀ i, c i = 0 := by
  classical
  let s : Finset (Fin m) := Finset.univ.filter (fun i => c i ≠ 0)
  let t : Finset (Fin m × Bool) := s.product Finset.univ
  let e (x : Fin m × Bool) : ℕ := if x.2 then 2*m+1-(x.1.val+1) else x.1.val+1
  let a (x : Fin m × Bool) : ℤ := c x.1
  have h2 : ¬ 2 ∣ (2*m+1) := by
    intro h
    obtain ⟨k,hk⟩ := h
    omega
  letI : NeZero (2*m+1) := ⟨by omega⟩
  have hbound : ∀ x ∈ t, e x < 2*m+1 := by
    rintro ⟨i,b⟩ _
    have hi := i.isLt
    cases b <;> simp [e] <;> omega
  have hinj : ∀ x ∈ t, ∀ y ∈ t, e x = e y → x = y := by
    rintro ⟨i,b⟩ _ ⟨j,d⟩ _ he
    have hi := i.isLt
    have hj := j.isLt
    cases b <;> cases d <;> simp [e] at he ⊢ <;>
      first | exact Fin.ext (by omega) | omega
  have ha : ∀ x ∈ t, a x ≠ 0 := by
    intro x hx
    exact (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).2
  have hsc : s.card ≤ 4 := by
    have hcost : s.card ≤ ∑ i ∈ s, (c i).natAbs := by
      rw [Finset.card_eq_sum_ones]
      apply Finset.sum_le_sum
      intro i hi
      have hn : (c i).natAbs ≠ 0 := by
        simpa using (Finset.mem_filter.mp hi).2
      omega
    have hsum : (∑ i ∈ s, (c i).natAbs) ≤ ∑ i, (c i).natAbs :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ s)
    omega
  have htc : t.card = s.card * 2 := by simp [t, Finset.card_product]
  have hfull : (∑ x : Fin m × Bool, (a x : L) * w^e x) = 0 := by
    rw [Fintype.sum_prod_type]
    simpa [a,e,Fintype.sum_bool,mul_add,add_comm] using hz
  have htz : (∑ x ∈ t, (a x : L) * w^e x) = 0 := by
    rw [Finset.sum_subset (Finset.subset_univ t) (fun x _ hx => by
      have hzero : c x.1 = 0 := by
        by_contra hn
        apply hx
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, Finset.mem_univ _⟩
      simp [a,hzero])]
    exact hfull
  intro i
  by_contra hi
  have hmem : (i,false) ∈ t := Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,Finset.mem_univ _⟩
  exact (even_short_zero_impossible (2*m+1) hw (prime_floor _ h2 h3) t a e
    hbound hinj ha ⟨(i,false),hmem⟩ (by omega) (by omega)) htz

#print axioms minimal_small_card
#print axioms even_short_zero_impossible
#print axioms odd_spectral_gap
end PathUAM.ShortGap
