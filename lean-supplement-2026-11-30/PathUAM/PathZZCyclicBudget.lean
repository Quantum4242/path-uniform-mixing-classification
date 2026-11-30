import PathUAM.PathZTwoPrimeProjection
import PathUAM.PathThreePrimeSupport
import PathUAM.PathConductorBudget
import Mathlib.Data.Nat.Squarefree

/-! # Support budgets in cyclic coordinates

These interfaces remove the factorization and coordinate choices from the
application of the two- and three-prime support theorems. In particular,
prime divisors can be selected directly from a squarefree reduced order.
The three-prime interface covers the odd conductor itself; removing an
order-two factor with signs is a separate obligation.
-/
namespace PathUAM.CyclicBudget
open scoped BigOperators
open PathUAM.Localization

set_option maxHeartbeats 4000000

/-- Select any two distinct prime divisors of a squarefree conductor. -/
theorem pair_of_divisors {I L : Type*} [DecidableEq I] [Field L] [CharZero L]
    (d : ℕ) (hd : Squarefree d) {w : L} (hw : IsPrimitiveRoot w d)
    (s : Finset I) (a : I → ℚ) (e : I → ℕ)
    (hm : MinimalZero (fun t => (a t : L) * w^(e t)) s)
    (hred : ∀ p : ℕ, p.Prime → p ∣ d →
      ∃ t ∈ s, ∃ t' ∈ s, e t % p ≠ e t' % p)
    (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpd : p ∣ d) (hqd : q ∣ d) : p+q ≤ s.card+2 := by
  have hcp := (Nat.coprime_primes hp hq).mpr hpq
  obtain ⟨m, hdm⟩ := hcp.mul_dvd_of_dvd_of_dvd hpd hqd
  have he : d = (m*p)*q := by rw [hdm]; ring
  have hs : Squarefree ((m*p)*q) := he ▸ hd
  have hc₂ := Nat.coprime_of_squarefree_mul hs
  have hc₁ := Nat.coprime_of_squarefree_mul (hs.squarefree_of_dvd (dvd_mul_right (m*p) q))
  letI : NeZero m := ⟨fun h => hd.ne_zero (by simp [he,h])⟩
  exact PathUAM.TwoPrimeProjection.cyclic_bound m p q hp hq hc₁ hc₂
    (he ▸ hw) s a e hm (hred p hp hpd) (hred q hq hqd)

/-- In the odd, 3-free family, four distinct prime factors are impossible
under the 20-term budget. Only the largest two factors are needed. -/
theorem four_large_impossible {I L : Type*} [DecidableEq I] [Field L] [CharZero L]
    (d : ℕ) (hd : Squarefree d) {w : L} (hw : IsPrimitiveRoot w d)
    (s : Finset I) (a : I → ℚ) (e : I → ℕ)
    (hm : MinimalZero (fun t => (a t : L) * w^(e t)) s)
    (hred : ∀ p : ℕ, p.Prime → p ∣ d →
      ∃ t ∈ s, ∃ t' ∈ s, e t % p ≠ e t' % p)
    (hb : s.card ≤ 20) (p q r u : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hu : u.Prime)
    (h5 : 5 ≤ p) (hpq : p < q) (hqr : q < r) (hru : r < u)
    (hrd : r ∣ d) (hud : u ∣ d) : False := by
  have hpair := pair_of_divisors d hd hw s a e hm hred r u hr hu hru.ne hrd hud
  have hq7 : 7 ≤ q := by
    by_contra hn
    have h6 : q = 6 := by omega
    subst q
    norm_num at hq
  have hr11 : 11 ≤ r := by
    by_contra hn
    have h8 : 8 ≤ r := by omega
    have h10 : r ≤ 10 := by omega
    interval_cases r <;> norm_num at hr
  have hu13 : 13 ≤ u := by
    by_contra hn
    have h12 : u = 12 := by omega
    subst u
    norm_num at hu
  omega

/-- A relation in the family with possible small prime 3 has at most
one prime divisor >= 11. This holds even before removing a factor 2. -/
theorem two_large_impossible {I L : Type*} [DecidableEq I] [Field L] [CharZero L]
    (d : ℕ) (hd : Squarefree d) {w : L} (hw : IsPrimitiveRoot w d)
    (s : Finset I) (a : I → ℚ) (e : I → ℕ)
    (hm : MinimalZero (fun t => (a t : L) * w^(e t)) s)
    (hred : ∀ p : ℕ, p.Prime → p ∣ d →
      ∃ t ∈ s, ∃ t' ∈ s, e t % p ≠ e t' % p)
    (hb : s.card ≤ 20) (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (h11 : 11 ≤ p) (hlt : p < q) (hpd : p ∣ d) (hqd : q ∣ d) : False := by
  have hpair := pair_of_divisors d hd hw s a e hm hred p q hp hq hlt.ne hpd hqd
  omega

/-- Every pair of prime divisors >=5 has one of the six allowed products. -/
theorem pair_candidate {I L : Type*} [DecidableEq I] [Field L] [CharZero L]
    (d : ℕ) (hd : Squarefree d) {w : L} (hw : IsPrimitiveRoot w d)
    (s : Finset I) (a : I → ℚ) (e : I → ℕ)
    (hm : MinimalZero (fun t => (a t : L) * w^(e t)) s)
    (hred : ∀ p : ℕ, p.Prime → p ∣ d →
      ∃ t ∈ s, ∃ t' ∈ s, e t % p ≠ e t' % p)
    (hb : s.card ≤ 20) (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (h5 : 5 ≤ p) (hlt : p < q) (hpd : p ∣ d) (hqd : q ∣ d) :
    p*q = 35 ∨ p*q = 55 ∨ p*q = 65 ∨ p*q = 85 ∨
    p*q = 77 ∨ p*q = 91 := by
  have h := pair_of_divisors d hd hw s a e hm hred p q hp hq hlt.ne hpd hqd
  exact PathUAM.ConductorBudget.two_prime_products p q hp hq h5 hlt (by omega)

/-- If 3 and a prime >=11 occur, the large prime is at most 19. -/
theorem three_large_bound {I L : Type*} [DecidableEq I] [Field L] [CharZero L]
    (d : ℕ) (hd : Squarefree d) {w : L} (hw : IsPrimitiveRoot w d)
    (s : Finset I) (a : I → ℚ) (e : I → ℕ)
    (hm : MinimalZero (fun t => (a t : L) * w^(e t)) s)
    (hred : ∀ p : ℕ, p.Prime → p ∣ d →
      ∃ t ∈ s, ∃ t' ∈ s, e t % p ≠ e t' % p)
    (hb : s.card ≤ 20) (p : ℕ) (hp : p.Prime) (h11 : 11 ≤ p)
    (h3d : 3 ∣ d) (hpd : p ∣ d) : p ≤ 19 := by
  have h := pair_of_divisors d hd hw s a e hm hred 3 p (by decide) hp (by omega) h3d hpd
  omega

/-- Reindex a minimal relation by a bijection, with exactly the same
subsum structure and cardinality. -/
private theorem reindex {X Y G : Type*} [DecidableEq X] [DecidableEq Y]
    [AddCommGroup G] (E : X ≃ Y) (s : Finset Y) (f : Y → G)
    (hm : MinimalZero f s) : MinimalZero (fun t => f (E t)) (s.map E.symm.toEmbedding) := by
  classical
  let S := s.map E.symm.toEmbedding
  have hmem (t : X) : t ∈ S ↔ E t ∈ s := by simp [S]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨t,ht⟩ := hm.1
    exact ⟨E.symm t,(hmem _).2 (by simpa using ht)⟩
  · change (∑ t ∈ S, f (E t)) = 0
    simp only [S, Finset.sum_map, Equiv.coe_toEmbedding, Equiv.apply_symm_apply]
    exact hm.2.1
  · intro t ht htn htz
    change t ⊂ S at ht
    let U := t.map E.toEmbedding
    have hsub : U ⊆ s := by
      intro y hy
      have hy' : E.symm y ∈ t := by simpa [U] using hy
      simpa using (hmem (E.symm y)).1 ((le_of_lt ht) hy')
    have hcard : U.card < s.card := by
      have h := Finset.card_lt_card ht
      simpa [U,S] using h
    have hproper : U ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, by
      intro he
      rw [he] at hcard
      omega⟩
    have hn : U.Nonempty := by
      obtain ⟨x,hx⟩ := htn
      exact ⟨E x, by simp [U,hx]⟩
    apply hm.2.2 U hproper hn
    simpa only [U, Finset.sum_map, Equiv.coe_toEmbedding] using htz

/-- Three-prime bound for an actual cyclic integer array, without a CRT
array or field-extension hypothesis supplied by the caller. -/
theorem triple_cyclic {L : Type*} [Field L] [CharZero L]
    (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p.Coprime q) (hc : (p*q).Coprime r)
    {w : L} (hw : IsPrimitiveRoot w ((p*q)*r))
    (c : Fin ((p*q)*r) → ℤ) (s : Finset (Fin ((p*q)*r)))
    (hout : ∀ t ∉ s, c t = 0)
    (hm : MinimalZero (fun t => (c t : L) * w^t.val) s)
    (hpvar : ∃ a ∈ s, ∃ b ∈ s, a.val % p ≠ b.val % p)
    (hqvar : ∃ a ∈ s, ∃ b ∈ s, a.val % q ≠ b.val % q)
    (hrvar : ∃ a ∈ s, ∃ b ∈ s, a.val % r ≠ b.val % r) :
    p+q+r ≤ s.card+4 := by
  classical
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : NeZero q := ⟨hq.ne_zero⟩
  letI : NeZero r := ⟨hr.ne_zero⟩
  letI : NeZero (p*q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  let E₁ := Equiv.ofBijective _ (PathUAM.ResidueCoordinates.index_bijective p q hpq)
  let E₂ := Equiv.ofBijective _ (PathUAM.ResidueCoordinates.index_bijective (p*q) r hc)
  let E : Fin p × Fin q × Fin r ≃ Fin ((p*q)*r) :=
    (Equiv.prodAssoc (Fin p) (Fin q) (Fin r)).symm.trans
      ((E₁.prodCongr (Equiv.refl (Fin r))).trans E₂)
  let S := s.map E.symm.toEmbedding
  let A (i : Fin p) (j : Fin q) (k : Fin r) := c (E (i,j,k))
  have hmem (t : Fin p × Fin q × Fin r) : t ∈ S ↔ E t ∈ s := by simp [S]
  have hexp (t : Fin p × Fin q × Fin r) :
      r*(q*t.1.val+p*t.2.1.val)+(p*q)*t.2.2.val ≡ (E t).val [MOD (p*q)*r] := by
    have h1 : q*t.1.val+p*t.2.1.val ≡ (E₁ (t.1,t.2.1)).val [MOD p*q] := by
      change (q*t.1.val+p*t.2.1.val) % (p*q) = (E₁ (t.1,t.2.1)).val % (p*q)
      rw [Nat.mod_eq_of_lt (E₁ (t.1,t.2.1)).isLt] <;> rfl
    have h2 : r*(E₁ (t.1,t.2.1)).val+(p*q)*t.2.2.val ≡ (E t).val [MOD (p*q)*r] := by
      change (r*(E₁ (t.1,t.2.1)).val+(p*q)*t.2.2.val) % ((p*q)*r) = (E t).val % ((p*q)*r)
      rw [Nat.mod_eq_of_lt (E t).isLt] <;> rfl
    have h := (h1.mul_left' r).add_right ((p*q)*t.2.2.val)
    rw [Nat.mul_comm r (p*q)] at h
    exact h.trans h2
  have pd : p ∣ (p*q)*r := dvd_trans (dvd_mul_right p q) (dvd_mul_right (p*q) r)
  have qd : q ∣ (p*q)*r := dvd_trans (dvd_mul_left q p) (dvd_mul_right (p*q) r)
  have rd : r ∣ (p*q)*r := dvd_mul_left r (p*q)
  have modp (t : Fin p × Fin q × Fin r) : (E t).val % p = (r*q*t.1.val) % p := by
    have h := (hexp t).of_dvd pd
    change (r*(q*t.1.val+p*t.2.1.val)+(p*q)*t.2.2.val) % p = (E t).val % p at h
    rw [← h]
    rw [show r*(q*t.1.val+p*t.2.1.val)+(p*q)*t.2.2.val =
      r*q*t.1.val + r*p*t.2.1.val + (p*q)*t.2.2.val by ring]
    have h1 : (r*p*t.2.1.val) % p = 0 := Nat.mod_eq_zero_of_dvd ⟨r*t.2.1.val,by ring⟩
    have h2 : ((p*q)*t.2.2.val) % p = 0 := Nat.mod_eq_zero_of_dvd ⟨q*t.2.2.val,by ring⟩
    simp [Nat.add_mod, h1,h2]
  have modq (t : Fin p × Fin q × Fin r) : (E t).val % q = (r*p*t.2.1.val) % q := by
    have h := (hexp t).of_dvd qd
    change (r*(q*t.1.val+p*t.2.1.val)+(p*q)*t.2.2.val) % q = (E t).val % q at h
    rw [← h]
    rw [show r*(q*t.1.val+p*t.2.1.val)+(p*q)*t.2.2.val =
      r*q*t.1.val + r*p*t.2.1.val + (p*q)*t.2.2.val by ring]
    have h1 : (r*q*t.1.val) % q = 0 := Nat.mod_eq_zero_of_dvd ⟨r*t.1.val,by ring⟩
    have h2 : ((p*q)*t.2.2.val) % q = 0 := Nat.mod_eq_zero_of_dvd ⟨p*t.2.2.val,by ring⟩
    simp [Nat.add_mod, h1,h2]
  have modr (t : Fin p × Fin q × Fin r) : (E t).val % r = ((p*q)*t.2.2.val) % r := by
    have h := (hexp t).of_dvd rd
    change (r*(q*t.1.val+p*t.2.1.val)+(p*q)*t.2.2.val) % r = (E t).val % r at h
    rw [← h]
    simp [Nat.add_mod]
  have vary {J : Type} (label : Fin p × Fin q × Fin r → J) (m : ℕ)
      (hv : ∃ a ∈ s, ∃ b ∈ s, a.val % m ≠ b.val % m)
      (he : ∀ x y, label x = label y → (E x).val % m = (E y).val % m) :
      ∃ x ∈ S, ∃ y ∈ S, label x ≠ label y := by
    obtain ⟨a,ha,b,hb,hab⟩ := hv
    refine ⟨E.symm a,(hmem _).2 (by simpa using ha), E.symm b,
      (hmem _).2 (by simpa using hb),?_⟩
    intro heq
    apply hab
    simpa only [Equiv.apply_symm_apply] using he _ _ heq
  have h1 := vary (J := Fin p) (fun t => t.1) p hpvar (by
    intro x y he
    calc
      (E x).val % p = (r*q*x.1.val) % p := modp x
      _ = (r*q*y.1.val) % p := congrArg (fun i : Fin p => (r*q*i.val) % p) he
      _ = (E y).val % p := (modp y).symm)
  have h2 := vary (J := Fin q) (fun t => t.2.1) q hqvar (by
    intro x y he
    calc
      (E x).val % q = (r*p*x.2.1.val) % q := modq x
      _ = (r*p*y.2.1.val) % q := congrArg (fun j : Fin q => (r*p*j.val) % q) he
      _ = (E y).val % q := (modq y).symm)
  have h3 := vary (J := Fin r) (fun t => t.2.2) r hrvar (by
    intro x y he
    calc
      (E x).val % r = ((p*q)*x.2.2.val) % r := modr x
      _ = ((p*q)*y.2.2.val) % r := congrArg (fun k : Fin r => ((p*q)*k.val) % r) he
      _ = (E y).val % r := (modr y).symm)
  let K := IntermediateField.adjoin ℚ ({w^r} : Set L)
  have hpos : 0 < (p*q)*r := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  have hx : IsPrimitiveRoot (w^r) (p*q) := IsPrimitiveRoot.pow hpos hw (Nat.mul_comm ..)
  have hy : IsPrimitiveRoot (w^(p*q)) r := IsPrimitiveRoot.pow hpos hw rfl
  let := hx.intermediateField_adjoin_isCyclotomicExtension ℚ
  let u : K := ⟨w^r, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩
  have hu : IsPrimitiveRoot u (p*q) := IsPrimitiveRoot.of_map_of_injective
    (f := algebraMap K L) (ζ := u) hx (algebraMap K L).injective
  have hterm (t : Fin p × Fin q × Fin r) :
      (A t.1 t.2.1 t.2.2 : L) * algebraMap K L ((u^q)^t.1.val) *
        algebraMap K L ((u^p)^t.2.1.val) * (w^(p*q))^t.2.2.val =
        (c (E t) : L) * w^(E t).val := by
    have he := congrArg (fun k : ℕ => w^k) (hexp t : _ % ((p*q)*r) = _ % ((p*q)*r))
    have hpow : w^(r*(q*t.1.val+p*t.2.1.val)+(p*q)*t.2.2.val) = w^(E t).val := by
      simpa only [hw.eq_orderOf, pow_mod_orderOf] using he
    rw [← hpow]
    simp only [A,map_pow]
    change (c (E t) : L) * ((w^r)^q)^t.1.val * ((w^r)^p)^t.2.1.val *
      (w^(p*q))^t.2.2.val = _
    simp only [pow_add, pow_mul] <;> ring
  have hm' := reindex E s (fun t => (c t : L)*w^t.val) hm
  have hmA : MinimalZero (fun t : Fin p × Fin q × Fin r =>
      (A t.1 t.2.1 t.2.2 : L) * algebraMap K L ((u^q)^t.1.val) *
      algebraMap K L ((u^p)^t.2.1.val) * (w^(p*q))^t.2.2.val) S := by
    simpa only [hterm,S] using hm'
  have hs (t : Fin p × Fin q × Fin r) (ht : t ∉ S) : A t.1 t.2.1 t.2.2 = 0 :=
    hout (E t) (fun h => ht ((hmem t).2 h))
  have hb := PathUAM.ThreePrimeSupport.minimal_bound p q r hp hq hr hpq hc K L hu hy A S hs hmA h1 h2 h3
  have hcost : (∑ k, ∑ i, ∑ j, if A i j k = 0 then 0 else 1) ≤ s.card := by
    let cost (t : Fin p × Fin q × Fin r) : ℕ := if A t.1 t.2.1 t.2.2 = 0 then 0 else 1
    calc
      _ = ∑ i, ∑ j, ∑ k, cost (i,j,k) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
      _ = ∑ t : Fin p × Fin q × Fin r, cost t := by
        simp only [Fintype.sum_prod_type]
      _ ≤ ∑ t : Fin p × Fin q × Fin r, if t ∈ S then (1:ℕ) else 0 := by
        apply Finset.sum_le_sum
        intro t _
        by_cases ht : t ∈ S
        · by_cases hz : A t.1 t.2.1 t.2.2 = 0 <;> simp [cost,ht,hz]
        · simp [cost,ht,hs t ht]
      _ = S.card := by
        have hfilter : (Finset.univ.filter
            (fun t : Fin p × Fin q × Fin r => t ∈ S)) = S := by
          ext t
          simp
        rw [← Finset.sum_filter, hfilter]
        simp
      _ = s.card := by
        change (s.map E.symm.toEmbedding).card = s.card
        simp
  omega

/-- In a three-prime odd conductor with all primes >=5, only 385 can
survive the 20-point budget. This calls the cyclic bound, not a presumed
Conway–Jones hypothesis. -/
theorem triple_candidate {L : Type*} [Field L] [CharZero L]
    (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (h5 : 5 ≤ p)
    {w : L} (hw : IsPrimitiveRoot w ((p*q)*r))
    (c : Fin ((p*q)*r) → ℤ) (s : Finset (Fin ((p*q)*r)))
    (hout : ∀ t ∉ s, c t = 0)
    (hm : MinimalZero (fun t => (c t : L) * w^t.val) s)
    (hpvar : ∃ a ∈ s, ∃ b ∈ s, a.val % p ≠ b.val % p)
    (hqvar : ∃ a ∈ s, ∃ b ∈ s, a.val % q ≠ b.val % q)
    (hrvar : ∃ a ∈ s, ∃ b ∈ s, a.val % r ≠ b.val % r)
    (hb : s.card ≤ 20) : (p*q)*r = 385 := by
  have hc₁ := (Nat.coprime_primes hp hq).mpr hpq.ne
  have hc₂ := (Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne
  have hc₃ := (Nat.coprime_primes hq hr).mpr hqr.ne
  have hc : (p*q).Coprime r := Nat.coprime_mul_iff_left.mpr ⟨hc₂,hc₃⟩
  have h := triple_cyclic p q r hp hq hr hc₁ hc hw c s hout hm hpvar hqvar hrvar
  have h' := PathUAM.ConductorBudget.three_prime_product p q r hp hq hr h5 hpq hqr (by omega)
  simpa only [mul_assoc] using h'

#print axioms pair_of_divisors
#print axioms four_large_impossible
#print axioms two_large_impossible
#print axioms pair_candidate
#print axioms three_large_bound
#print axioms triple_cyclic
#print axioms triple_candidate
end PathUAM.CyclicBudget
