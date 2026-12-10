import PathUAM.PathZZZZZZZZZZZZZZZZZZZZZZZCyclic385

/-! Part I §3.1–3.5. Obtain the conductor inventory directly from the
normalized minimal relation, then eliminate 385 inside the full symmetric
cyclic relation. No Conway–Jones bound is assumed as an axiom. -/
namespace PathUAM.ConductorInventory
open scoped BigOperators
open PathUAM.Localization PathUAM.Conductor385Closure

private theorem no_repeat (d p a b : ℕ) (hd : Squarefree d) (hp : p.Prime)
    (hab : a*b ∣ d) (ha : p ∣ a) (hb : p ∣ b) : False :=
  (Nat.squarefree_iff_prime_squarefree.mp hd p hp) ((mul_dvd_mul ha hb).trans hab)

-- Keep the finite prime enumeration separate from the cyclotomic context.
set_option maxHeartbeats 2000000 in
private theorem triple_cases (p q r : ℕ)
    (hpC : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17)
    (hqC : q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17)
    (hrC : r = 5 ∨ r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hsum : p + q + r ≤ 24) :
    (p=5 ∧ q=7 ∧ r=11) ∨ (p=5 ∧ q=11 ∧ r=7) ∨
    (p=7 ∧ q=5 ∧ r=11) ∨ (p=7 ∧ q=11 ∧ r=5) ∨
    (p=11 ∧ q=5 ∧ r=7) ∨ (p=11 ∧ q=7 ∧ r=5) := by
  rcases hpC with hp|hp|hp|hp|hp <;>
    rcases hqC with hq|hq|hq|hq|hq <;>
    rcases hrC with hr|hr|hr|hr|hr <;> omega

set_option maxHeartbeats 2000000 in
/-- Factor a normalized squarefree conductor without assuming its number
of prime divisors. Two-prime projection excludes a fourth factor, and
three-prime projection restricts the triple to 5,7,11. -/
theorem normalized_inventory {I L : Type*} [DecidableEq I] [Field L] [CharZero L]
    (d : ℕ) (hd : 1 < d) (hsq : Squarefree d) {w : L} (hw : IsPrimitiveRoot w d)
    (s : Finset I) (a : I → ℤ) (E : I → ℕ)
    (hb : s.card ≤ 20) (hbound : ∀ i ∈ s, E i < d)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, E i = E j → i = j)
    (hm : MinimalZero (fun i => (a i : L)*w^E i) s)
    (hred : ∀ p : ℕ, p.Prime → p ∣ d → ∃ i ∈ s, ∃ j ∈ s, E i % p ≠ E j % p)
    (hfloor : ∀ p : ℕ, p.Prime → p ∣ d → 5 ≤ p) :
    d.Prime ∨ d = 35 ∨ d = 55 ∨ d = 65 ∨ d = 85 ∨ d = 77 ∨ d = 91 ∨ d = 385 := by
  classical
  let A : I → ℚ := fun i => (a i : ℚ)
  have hmQ : MinimalZero (fun i => (A i : L)*w^E i) s := by
    simpa only [A, Rat.cast_intCast] using hm
  have pair (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
      (hpd : p ∣ d) (hqd : q ∣ d) : p+q ≤ 22 := by
    have H := PathUAM.CyclicBudget.pair_of_divisors d hsq hw s A E hmQ hred p q hp hq hne hpd hqd
    omega
  obtain ⟨p,hp,k,hk⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
  have hpd : p ∣ d := ⟨k,hk⟩
  by_cases hk1 : k = 1
  · left; rw [hk,hk1,mul_one]; exact hp
  obtain ⟨q,hq,l,hl⟩ := Nat.exists_prime_and_dvd hk1
  have hqd : q ∣ d := dvd_trans (show q ∣ k from ⟨l,hl⟩) (by rw [hk]; exact dvd_mul_left k p)
  have hpq : p ≠ q := by
    intro he; subst q
    exact no_repeat d p p k hsq hp (by rw [← hk]) (dvd_refl _) ⟨l,hl⟩
  have hp5 := hfloor p hp hpd
  have hq5 := hfloor q hq hqd
  have hpqb := pair p q hp hq hpq hpd hqd
  by_cases hl1 : l = 1
  · have he : d = p*q := by rw [hk,hl,hl1,mul_one]
    right
    rcases lt_or_gt_of_ne hpq with h|h
    · rw [he]
      have H := PathUAM.ConductorBudget.two_prime_products p q hp hq hp5 h hpqb
      rcases H with H|H|H|H|H|H <;> simp [H]
    · rw [he,mul_comm p q]
      have H := PathUAM.ConductorBudget.two_prime_products q p hq hp hq5 h (by omega)
      rcases H with H|H|H|H|H|H <;> simp [H]
  obtain ⟨r,hr,u,hu⟩ := Nat.exists_prime_and_dvd hl1
  have hld : l ∣ d := dvd_trans (show l ∣ k by rw [hl]; exact dvd_mul_left l q) (by rw [hk]; exact dvd_mul_left k p)
  have hrd : r ∣ d := dvd_trans ⟨u,hu⟩ hld
  have hpr : p ≠ r := by
    intro he; subst r
    exact no_repeat d p p k hsq hp (by rw [← hk]) (dvd_refl _) (dvd_trans ⟨u,hu⟩ (by rw [hl]; exact dvd_mul_left l q))
  have hqr : q ≠ r := by
    intro he; subst r
    exact no_repeat d q q l hsq hq (by rw [← hl,hk]; exact dvd_mul_left k p) (dvd_refl _) ⟨u,hu⟩
  have hr5 := hfloor r hr hrd
  have hprb := pair p r hp hr hpr hpd hrd
  have hqrb := pair q r hq hr hqr hqd hrd
  have hpC := PathUAM.ConductorBudget.prime_choices p hp hp5 (by omega)
  have hqC := PathUAM.ConductorBudget.prime_choices q hq hq5 (by omega)
  have hrC := PathUAM.ConductorBudget.prime_choices r hr hr5 (by omega)
  have hu1 : u = 1 := by
    by_contra hne
    obtain ⟨v,hv,z,hz⟩ := Nat.exists_prime_and_dvd hne
    have hvu : v ∣ u := ⟨z,hz⟩
    have hvl : v ∣ l := hvu.trans (by rw [hu]; exact dvd_mul_left u r)
    have hvk : v ∣ k := hvl.trans (by rw [hl]; exact dvd_mul_left l q)
    have hvd : v ∣ d := hvl.trans hld
    have hpv : p ≠ v := by
      intro he; subst v
      exact no_repeat d p p k hsq hp (by rw [← hk]) (dvd_refl _) hvk
    have hqv : q ≠ v := by
      intro he; subst v
      exact no_repeat d q q l hsq hq (by rw [← hl,hk]; exact dvd_mul_left k p) (dvd_refl _) hvl
    have hrv : r ≠ v := by
      intro he; subst v
      exact no_repeat d r r u hsq hr (by rw [← hu]; exact hld) (dvd_refl _) hvu
    have hv5 := hfloor v hv hvd
    have hpvb := pair p v hp hv hpv hpd hvd
    have hqvb := pair q v hq hv hqv hqd hvd
    have hrvb := pair r v hr hv hrv hrd hvd
    have hvC := PathUAM.ConductorBudget.prime_choices v hv hv5 (by omega)
    omega
  have he : d = (p*q)*r := by rw [hk,hl,hu,hu1,mul_one,mul_assoc]
  have hcpq := (Nat.coprime_primes hp hq).mpr hpq
  have hcpr := (Nat.coprime_primes hp hr).mpr hpr
  have hcqr := (Nat.coprime_primes hq hr).mpr hqr
  have hc : (p*q).Coprime r := Nat.coprime_mul_iff_left.mpr ⟨hcpr,hcqr⟩
  have htr := PathUAM.RelationTransport.indexed_triple_bound p q r hp hq hr hcpq hc
    (he ▸ hw) s a E (by simpa only [← he] using hbound) hinj hm
    (hred p hp hpd) (hred q hq hqd) (hred r hr hrd)
  have hsum : p + q + r ≤ 24 := htr.trans (Nat.add_le_add_right hb 4)
  have hcases := triple_cases p q r hpC hqC hrC hpq hpr hqr hsum
  right; right; right; right; right; right; right
  rcases hcases with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> norm_num at he ⊢ <;> exact he

/-- In a symmetric or antisymmetric short cyclic relation, every minimal
block has either prime conductor or one of the six two-prime conductors.
The actual normal form is returned together with its defining properties. -/
theorem block_inventory {L : Type*} [Field L] [CharZero L]
    (n : ℕ) [NeZero n] (hnodd : n % 2 = 1) {w : L} (hw : IsPrimitiveRoot w n)
    (c : Fin n → ℤ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (h0 : c 0 = 0)
    (href : ∀ i, c (reflect n i) = ε*c i)
    (s t : Finset (Fin n)) (hs : ∀ i, i ∈ s ↔ c i ≠ 0) (ht : t ⊆ s)
    (hz : (∑ i ∈ s, (c i : L)*w^i.val) = 0)
    (hweight : (∑ i ∈ s, (c i).natAbs) ≤ 20)
    (hm : MinimalZero (fun i => (c i : L)*w^i.val) t)
    (hfloor : ∀ p : ℕ, p.Prime → p ∣ n → 5 ≤ p) :
    ∃ d g r : ℕ, ∃ E : Fin n → ℕ,
      (d.Prime ∨ d=35 ∨ d=55 ∨ d=65 ∨ d=85 ∨ d=77 ∨ d=91) ∧
      1 < d ∧ n=g*d ∧ r<g ∧ Squarefree d ∧
      (∀ i ∈ t, i.val=r+g*E i) ∧ (∀ i ∈ t, E i<d) ∧
      (∀ i ∈ t, ∀ j ∈ t, E i=E j → i=j) ∧
      IsPrimitiveRoot (w^g) d ∧ MinimalZero (fun i => (c i : L)*(w^g)^E i) t ∧
      (∀ p : ℕ, p.Prime → p ∣ d → ∃ i ∈ t, ∃ j ∈ t, E i % p ≠ E j % p) := by
  classical
  let A : Fin n → ℚ := fun i => (c i : ℚ)
  have hmQ : MinimalZero (fun i => (A i : L)*w^i.val) t := by
    simpa only [A, Rat.cast_intCast] using hm
  have hnz (i : Fin n) (hi : i ∈ t) : (A i : L)*w^i.val ≠ 0 := by
    have hc := (hs i).mp (ht hi)
    exact mul_ne_zero (by simpa [A] using hc) (pow_ne_zero _ (hw.ne_zero (NeZero.ne n)))
  obtain ⟨d,g,r,E,hd,hnd,hr,hsq,hE,hEb,hEi,hwg,hm',hred⟩ :=
    PathUAM.ReducedConductor.minimal_squarefree_coset n hw t A (fun i => i.val) hmQ
      (fun i _ => i.isLt) (fun i _ j _ h => Fin.ext h) hnz
  have hmZ : MinimalZero (fun i => (c i : L)*(w^g)^E i) t := by
    simpa only [A, Rat.cast_intCast] using hm'
  have hc : s.card ≤ 20 := by
    have H : s.card ≤ ∑ i ∈ s, (c i).natAbs := by
      rw [Finset.card_eq_sum_ones]
      apply Finset.sum_le_sum
      intro i hi
      have h := (hs i).mp hi
      omega
    omega
  have hdn : d ∣ n := by rw [hnd]; exact dvd_mul_left d g
  have H := normalized_inventory d hd hsq hwg t c E ((Finset.card_le_card ht).trans hc)
    hEb hEi hmZ hred (fun p hp hpd => hfloor p hp (hpd.trans hdn))
  have hne : d ≠ 385 := by
    intro he; subst d
    exact PathUAM.Cyclic385.exclude_block n hnodd hw c ε hε h0 href s t hs ht hz hweight hm
      g r E hnd hr hE hEb hEi hwg hmZ hred
  have hclass : d.Prime ∨ d=35 ∨ d=55 ∨ d=65 ∨ d=85 ∨ d=77 ∨ d=91 := by
    rcases H with h|h|h|h|h|h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    · exact (hne h).elim
  exact ⟨d,g,r,E,hclass,hd,hnd,hr,hsq,hE,hEb,hEi,hwg,hmZ,hred⟩

#print axioms normalized_inventory
#print axioms block_inventory
end PathUAM.ConductorInventory
