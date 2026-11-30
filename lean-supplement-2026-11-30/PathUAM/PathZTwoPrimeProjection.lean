import PathUAM.PathResidueCoordinates
import PathUAM.PathLocalization
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! # Two prime projections of minimal vanishing relations

A short relation need not be classified for every possible conductor.
Compress all but two chosen prime coordinates by evaluation. Minimality
prevents a nonempty compressed fiber from vanishing. The compressed matrix
has additive form over the remaining cyclotomic field. This gives the
usual two-prime support estimate even when other prime factors are present.

This estimate is weaker than the general Conway–Jones bound, but is enough
to exclude four or more odd primes >= 5, and three or more primes from
{3} union {p | p >= 11}, under the manuscript's 20-term budget.
-/
namespace PathUAM.TwoPrimeProjection
open scoped BigOperators
open PathUAM.Localization

set_option maxHeartbeats 4000000

/-- The additive-matrix counting argument does not require integer entries. -/
theorem additive_support {L : Type*} [AddCommGroup L] [DecidableEq L]
    (p q : ℕ) (B : Fin p → Fin q → L)
    (a : Fin p → L) (b : Fin q → L) (hab : ∀ i j, B i j = a i + b j)
    (rows : ∃ i k j, B i j ≠ B k j) (cols : ∃ j l i, B i j ≠ B i l) :
    p+q ≤ (∑ i, ∑ j, if B i j = 0 then 0 else 1) + 2 := by
  classical
  obtain ⟨i,k,j₀,hrw⟩ := rows
  obtain ⟨j,l,i₀,hcl⟩ := cols
  have hik : i ≠ k := by rintro rfl; exact hrw rfl
  have ha : a i ≠ a k := by intro he; exact hrw (by simp [hab,he])
  have hb : b j ≠ b l := by intro he; exact hcl (by simp [hab,he])
  let cost (x : Fin p) := ∑ y, if B x y = 0 then 0 else 1
  have hevery (x : Fin p) : 1 ≤ cost x := by
    have pick (y : Fin q) (hy : B x y ≠ 0) : 1 ≤ cost x := by
      have H := Finset.single_le_sum (f := fun z => if B x z = 0 then 0 else 1)
        (fun z _ => Nat.zero_le _) (Finset.mem_univ y)
      simpa [cost,hy] using H
    by_cases hj : B x j = 0
    · apply pick l
      intro hl
      apply hb
      rw [hab] at hj hl
      exact add_left_cancel (hj.trans hl.symm)
    · exact pick j hj
  have hpair : q ≤ cost i + cost k := by
    unfold cost
    rw [← Finset.sum_add_distrib]
    calc q = ∑ _ : Fin q, 1 := by simp
         _ ≤ _ := ?_
    apply Finset.sum_le_sum
    intro y _
    by_cases hy : B i y = 0
    · have hk : B k y ≠ 0 := by
        intro he
        apply ha
        rw [hab] at hy he
        exact add_right_cancel (hy.trans he.symm)
      simp [hy,hk]
    · simp [hy]
  let S := (Finset.univ : Finset (Fin p)).erase i
  have hk : k ∈ S := Finset.mem_erase.mpr ⟨hik.symm,Finset.mem_univ _⟩
  have hrest := Finset.sum_le_sum (s := S.erase k) (fun x _ => hevery x)
  have eq1 := Finset.sum_erase_add (Finset.univ : Finset (Fin p)) cost (Finset.mem_univ i)
  have eq2 := Finset.sum_erase_add S cost hk
  have hc : (S.erase k).card + 2 = p := by
    have h1 := Finset.card_erase_add_one (Finset.mem_univ i)
    have h2 := Finset.card_erase_add_one hk
    simp only [Finset.card_univ,Fintype.card_fin] at h1
    change S.card + 1 = p at h1
    omega
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hrest
  change (∑ x ∈ S, cost x) + cost i = _ at eq1
  change p + q ≤ (∑ x, cost x) + 2
  omega

/-- Equal slice values for a relation given as an arbitrary finite list of
indexed root terms, rather than a dense rectangular integer array. -/
private theorem prime_fibers {I L : Type*} [DecidableEq I] [Field L] [CharZero L]
    (m p : ℕ) [NeZero m] (hp : p.Prime) (hc : m.Coprime p)
    {u v : L} (hu : IsPrimitiveRoot u m) (hv : IsPrimitiveRoot v p)
    (s : Finset I) (a : I → ℚ) (e : I → ℕ) (x : I → Fin p)
    (hz : (∑ t ∈ s, (a t : L) * u^(e t) * v^(x t).val) = 0) :
    ∀ j k, (∑ t ∈ s.filter (fun t => x t = j), (a t : L) * u^(e t)) =
      ∑ t ∈ s.filter (fun t => x t = k), (a t : L) * u^(e t) := by
  classical
  let K := IntermediateField.adjoin ℚ ({u} : Set L)
  let := hu.intermediateField_adjoin_isCyclotomicExtension ℚ
  let uK : K := ⟨u, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩
  let c (j : Fin p) : K := ∑ t ∈ s.filter (fun t => x t = j), (a t : K) * uK^(e t)
  have hc' (j : Fin p) : algebraMap K L (c j) =
      ∑ t ∈ s.filter (fun t => x t = j), (a t : L) * u^(e t) := by simp [c,uK]
  have piece (j : Fin p) : algebraMap K L (c j) * v^j.val =
      ∑ t ∈ s.filter (fun t => x t = j), (a t : L) * u^(e t) * v^(x t).val := by
    rw [hc' j, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t ht
    rw [(Finset.mem_filter.mp ht).2]
  have hsum : (∑ j, algebraMap K L (c j) * v^j.val) = 0 := by
    simp_rw [piece]
    rw [Finset.sum_fiberwise_of_maps_to (fun t (_ : t ∈ s) => Finset.mem_univ (x t))]
    exact hz
  have he := (PathUAM.RelativeCyclotomic.prime_slices m p hp hc K L hv c).mp hsum
  intro j k
  rw [← hc' j, ← hc' k, he j k]

/-- Compress a genuine minimal relation along all but two prime coordinates.
The root of order m may be arbitrary, including m = 1. No bound on the
number of prime factors of m is assumed. -/
theorem factored_bound {I L : Type*} [DecidableEq I] [Field L] [CharZero L]
    (m p q : ℕ) [NeZero m] (hp : p.Prime) (hq : q.Prime)
    (hmp : m.Coprime p) (hmpq : (m*p).Coprime q)
    {w : L} (hw : IsPrimitiveRoot w ((m*p)*q))
    (s : Finset I) (a : I → ℚ) (e : I → ℕ)
    (x : I → Fin p) (y : I → Fin q)
    (hm : MinimalZero (fun t => (a t : L) * (w^(p*q))^(e t) *
      (w^(m*q))^(x t).val * (w^(m*p))^(y t).val) s)
    (hxvar : ∃ t ∈ s, ∃ t' ∈ s, x t ≠ x t')
    (hyvar : ∃ t ∈ s, ∃ t' ∈ s, y t ≠ y t') : p+q ≤ s.card+2 := by
  classical
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : NeZero q := ⟨hq.ne_zero⟩
  letI : NeZero (m*p) := ⟨mul_ne_zero (NeZero.ne m) hp.ne_zero⟩
  have hpos : 0 < (m*p)*q := Nat.mul_pos (Nat.mul_pos (NeZero.pos m) hp.pos) hq.pos
  let u := w^(p*q)
  let v := w^(m*q)
  let z := w^(m*p)
  have hu : IsPrimitiveRoot u m := IsPrimitiveRoot.pow hpos hw (by ring)
  have hv : IsPrimitiveRoot v p := IsPrimitiveRoot.pow hpos hw (by ring)
  have hz : IsPrimitiveRoot z q := IsPrimitiveRoot.pow hpos hw rfl
  have huw : IsPrimitiveRoot (w^q) (m*p) := IsPrimitiveRoot.pow hpos hw (by ring)
  let base (t : I) : L := (a t : L) * u^(e t)
  let f (t : I) := base t * v^(x t).val * z^(y t).val
  change MinimalZero f s at hm
  let X (i : Fin p) := s.filter (fun t => x t = i)
  let Y (j : Fin q) := s.filter (fun t => y t = j)
  let cell (i : Fin p) (j : Fin q) := s.filter (fun t => x t = i ∧ y t = j)
  have cellY (i : Fin p) (j : Fin q) : (Y j).filter (fun t => x t = i) = cell i j := by
    ext t; simp [Y,cell,and_assoc,and_left_comm,and_comm]
  have cellX (i : Fin p) (j : Fin q) : (X i).filter (fun t => y t = j) = cell i j := by
    ext t; simp [X,cell,and_assoc,and_left_comm,and_comm]
  let B (i : Fin p) (j : Fin q) : L := ∑ t ∈ cell i j, base t
  have col (j : Fin q) : (∑ t ∈ Y j, base t * v^(x t).val) =
      ∑ i, B i j * v^i.val := by
    calc
      _ = ∑ i : Fin p, ∑ t ∈ (Y j).filter (fun t => x t = i), base t * v^(x t).val := by
        rw [Finset.sum_fiberwise_of_maps_to (fun t (_ : t ∈ Y j) => Finset.mem_univ (x t))]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [B, ← cellY, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro t ht
        rw [(Finset.mem_filter.mp ht).2]
  have row (i : Fin p) : (∑ t ∈ X i, base t * z^(y t).val) =
      ∑ j, B i j * z^j.val := by
    calc
      _ = ∑ j : Fin q, ∑ t ∈ (X i).filter (fun t => y t = j), base t * z^(y t).val := by
        rw [Finset.sum_fiberwise_of_maps_to (fun t (_ : t ∈ X i) => Finset.mem_univ (y t))]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [B, ← cellX, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro t ht
        rw [(Finset.mem_filter.mp ht).2]
  -- The q-coordinate slices have equal value by relative cyclotomic irreducibility.
  have hexp (t : I) : (a t : L) * (w^q)^(p*e t+m*(x t).val) =
      base t * v^(x t).val := by
    simp only [base,u,v,pow_add,← pow_mul]
    rw [show q*(p*e t) = (p*q)*e t by ring,
        show q*(m*(x t).val) = (m*q)*(x t).val by ring]
    ring
  have htotal : (∑ t ∈ s, (a t : L) * (w^q)^(p*e t+m*(x t).val) * z^(y t).val) = 0 := by
    calc
      _ = ∑ t ∈ s, f t := by
        apply Finset.sum_congr rfl
        intro t _
        rw [hexp]
      _ = 0 := hm.2.1
  have hcols (j k : Fin q) : (∑ i, B i j * v^i.val) = ∑ i, B i k * v^i.val := by
    have he := prime_fibers (m*p) q hq hmpq huw hz s a (fun t => p*e t+m*(x t).val) y htotal j k
    simp only [hexp] at he
    exact (col j).symm.trans (he.trans (col k))
  -- The difference of two columns has coefficients in the m-th cyclotomic field.
  let K := IntermediateField.adjoin ℚ ({u} : Set L)
  let := hu.intermediateField_adjoin_isCyclotomicExtension ℚ
  let uK : K := ⟨u, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩
  let BK (i : Fin p) (j : Fin q) : K := ∑ t ∈ cell i j, (a t : K) * uK^(e t)
  have mapBK (i : Fin p) (j : Fin q) : algebraMap K L (BK i j) = B i j := by simp [BK,B,base,uK]
  have diffconstant (i l : Fin p) (j k : Fin q) : B i j - B i k = B l j - B l k := by
    have hsum : (∑ h, algebraMap K L (BK h j - BK h k) * v^h.val) = 0 := by
      simp only [map_sub, mapBK, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
      exact hcols j k
    have he := (PathUAM.RelativeCyclotomic.prime_slices m p hp hmp K L hv
      (fun h => BK h j - BK h k)).mp hsum i l
    have hmap := congrArg (algebraMap K L) he
    simpa only [map_sub,mapBK] using hmap
  let i₀ : Fin p := ⟨0,hp.pos⟩
  let j₀ : Fin q := ⟨0,hq.pos⟩
  have hadd (i : Fin p) (j : Fin q) : B i j = B i j₀ + (B i₀ j - B i₀ j₀) := by
    have he := diffconstant i i₀ j j₀
    calc B i j = B i j₀ + (B i j - B i j₀) := by ring
         _ = _ := by rw [he]
  -- If the compressed matrix is constant in one direction, each fiber in
  -- the other direction is a zero subsum. Minimality forbids this.
  have sumv : (∑ i : Fin p, v^i.val) = 0 := by
    simpa using (IsPrimitiveRoot.sum_eq_zero_iff_forall_eq_int hp hv (fun _ => (1 : ℤ))).mpr (fun _ _ => rfl)
  have sumz : (∑ j : Fin q, z^j.val) = 0 := by
    simpa using (IsPrimitiveRoot.sum_eq_zero_iff_forall_eq_int hq hz (fun _ => (1 : ℤ))).mpr (fun _ _ => rfl)
  have hrows : ∃ i l j, B i j ≠ B l j := by
    by_contra h
    push_neg at h
    obtain ⟨t,ht,t',ht',hdiff⟩ := hyvar
    let j := y t
    have htY : t ∈ Y j := Finset.mem_filter.mpr ⟨ht,rfl⟩
    have hnY : t' ∉ Y j := by
      intro hmem
      exact hdiff (Finset.mem_filter.mp hmem).2.symm
    have hsub : Y j ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset .., fun he => hnY (he.symm ▸ ht')⟩
    apply hm.2.2 _ hsub ⟨t,htY⟩
    calc
      (∑ t ∈ Y j, f t) = (∑ t ∈ Y j, base t * v^(x t).val) * z^j.val := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k hk
        change base k * v^(x k).val * z^(y k).val = _
        rw [(Finset.mem_filter.mp hk).2]
      _ = (∑ i, B i j * v^i.val) * z^j.val := by rw [col]
      _ = (B i₀ j * (∑ i : Fin p, v^i.val)) * z^j.val := by
        rw [Finset.mul_sum]
        apply congrArg (fun h : L => h * z^j.val)
        apply Finset.sum_congr rfl
        intro i _
        rw [h i i₀ j]
      _ = 0 := by rw [sumv]; simp
  have hcols' : ∃ j k i, B i j ≠ B i k := by
    by_contra h
    push_neg at h
    obtain ⟨t,ht,t',ht',hdiff⟩ := hxvar
    let i := x t
    have htX : t ∈ X i := Finset.mem_filter.mpr ⟨ht,rfl⟩
    have hnX : t' ∉ X i := by
      intro hmem
      exact hdiff (Finset.mem_filter.mp hmem).2.symm
    have hsub : X i ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset .., fun he => hnX (he.symm ▸ ht')⟩
    apply hm.2.2 _ hsub ⟨t,htX⟩
    calc
      (∑ t ∈ X i, f t) = (∑ t ∈ X i, base t * z^(y t).val) * v^i.val := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k hk
        change base k * v^(x k).val * z^(y k).val = _
        rw [(Finset.mem_filter.mp hk).2]
        ring
      _ = (∑ j, B i j * z^j.val) * v^i.val := by rw [row]
      _ = (B i j₀ * (∑ j : Fin q, z^j.val)) * v^i.val := by
        rw [Finset.mul_sum]
        apply congrArg (fun h : L => h * v^i.val)
        apply Finset.sum_congr rfl
        intro j _
        rw [h j j₀ i]
      _ = 0 := by rw [sumz]; simp
  -- A nonzero cell value can only come from a nonempty original fiber.
  have cost (i : Fin p) (j : Fin q) : (if B i j = 0 then 0 else 1) ≤ (cell i j).card := by
    by_cases he : B i j = 0
    · simp [he]
    · have hn : (cell i j).Nonempty := by
        by_contra h
        have h0 := Finset.not_nonempty_iff_eq_empty.mp h
        exact he (by simp [B,h0])
      simpa [he] using (Finset.card_pos.mpr hn)
  have count : (∑ i, ∑ j, (cell i j).card) = s.card := by
    have h1 (i : Fin p) : (∑ j, (cell i j).card) = (X i).card := by
      simp_rw [← cellX]
      exact (Finset.card_eq_sum_card_fiberwise (f := y) (s := X i)
        (t := Finset.univ) (fun t _ => Finset.mem_univ (y t))).symm
    simp_rw [h1]
    exact (Finset.card_eq_sum_card_fiberwise (f := x) (s := s)
      (t := Finset.univ) (fun t _ => Finset.mem_univ (x t))).symm
  have hcost : (∑ i, ∑ j, if B i j = 0 then 0 else 1) ≤ s.card := by
    rw [← count]
    exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => cost i j))
  have hbound := additive_support p q B (fun i => B i j₀) (fun j => B i₀ j - B i₀ j₀) hadd hrows hcols'
  omega

/-- Direct cyclic version: choose CRT coordinates, retaining the original
index set and all coefficients. Variation modulo p and q is precisely the
input supplied by ReducedConductor.minimal_squarefree_coset. -/
theorem cyclic_bound {I L : Type*} [DecidableEq I] [Field L] [CharZero L]
    (m p q : ℕ) [NeZero m] (hp : p.Prime) (hq : q.Prime)
    (hmp : m.Coprime p) (hmpq : (m*p).Coprime q)
    {w : L} (hw : IsPrimitiveRoot w ((m*p)*q))
    (s : Finset I) (a : I → ℚ) (e : I → ℕ)
    (hm : MinimalZero (fun t => (a t : L) * w^(e t)) s)
    (hpvar : ∃ t ∈ s, ∃ t' ∈ s, e t % p ≠ e t' % p)
    (hqvar : ∃ t ∈ s, ∃ t' ∈ s, e t % q ≠ e t' % q) : p+q ≤ s.card+2 := by
  classical
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : NeZero q := ⟨hq.ne_zero⟩
  letI : NeZero (m*p) := ⟨mul_ne_zero (NeZero.ne m) hp.ne_zero⟩
  have hpos : 0 < (m*p)*q := Nat.mul_pos (Nat.mul_pos (NeZero.pos m) hp.pos) hq.pos
  let E₁ := Equiv.ofBijective _ (PathUAM.ResidueCoordinates.index_bijective (m*p) q hmpq)
  let E₂ := Equiv.ofBijective _ (PathUAM.ResidueCoordinates.index_bijective m p hmp)
  let eFin (t : I) : Fin ((m*p)*q) := ⟨e t % ((m*p)*q), Nat.mod_lt _ hpos⟩
  let out (t : I) : Fin (m*p) × Fin q := E₁.symm (eFin t)
  let inn (t : I) : Fin m × Fin p := E₂.symm (out t).1
  let x (t : I) : Fin p := (inn t).2
  let y (t : I) : Fin q := (out t).2
  let r (t : I) : ℕ := (inn t).1.val
  let E (t : I) : ℕ := (p*q)*r t + (m*q)*(x t).val + (m*p)*(y t).val
  have houter (t : I) : q*(out t).1.val+(m*p)*(y t).val ≡ e t [MOD (m*p)*q] := by
    have h := congrArg Fin.val (E₁.apply_symm_apply (eFin t))
    change (q*(out t).1.val+(m*p)*(y t).val) % ((m*p)*q) = e t % ((m*p)*q) at h
    exact h
  have hinner (t : I) : p*r t+m*(x t).val ≡ (out t).1.val [MOD m*p] := by
    have h := congrArg Fin.val (E₂.apply_symm_apply (out t).1)
    change (p*r t+m*(x t).val) % (m*p) = (out t).1.val at h
    change (p*r t+m*(x t).val) % (m*p) = (out t).1.val % (m*p)
    rw [Nat.mod_eq_of_lt (out t).1.isLt]
    exact h
  have he (t : I) : E t ≡ e t [MOD (m*p)*q] := by
    have h := ((hinner t).mul_left' q).add_right ((m*p)*(y t).val)
    rw [Nat.mul_comm q (m*p)] at h
    have h' := h.trans (houter t)
    change (p*q)*r t+(m*q)*(x t).val+(m*p)*(y t).val ≡ e t [MOD (m*p)*q]
    convert h' using 1 <;> ring
  have hpdiv : p ∣ (m*p)*q := dvd_trans (dvd_mul_left p m) (dvd_mul_right (m*p) q)
  have hqdiv : q ∣ (m*p)*q := dvd_mul_left q (m*p)
  have hpmod (t : I) : e t % p = ((m*q)*(x t).val) % p := by
    have h := (he t).of_dvd hpdiv
    change E t % p = e t % p at h
    rw [← h]
    have h1 : ((p*q)*r t) % p = 0 := Nat.mod_eq_zero_of_dvd
      (dvd_trans (dvd_mul_right p q) (dvd_mul_right (p*q) (r t)))
    have h2 : ((m*p)*(y t).val) % p = 0 := Nat.mod_eq_zero_of_dvd
      (dvd_trans (dvd_mul_left p m) (dvd_mul_right (m*p) (y t).val))
    simp [E, Nat.add_mod, h1, h2]
  have hqmod (t : I) : e t % q = ((m*p)*(y t).val) % q := by
    have h := (he t).of_dvd hqdiv
    change E t % q = e t % q at h
    rw [← h]
    have h1 : ((p*q)*r t) % q = 0 := Nat.mod_eq_zero_of_dvd
      (dvd_trans (dvd_mul_left q p) (dvd_mul_right (p*q) (r t)))
    have h2 : ((m*q)*(x t).val) % q = 0 := Nat.mod_eq_zero_of_dvd
      (dvd_trans (dvd_mul_left q m) (dvd_mul_right (m*q) (x t).val))
    simp [E, Nat.add_mod, h1, h2]
  have hxvar : ∃ t ∈ s, ∃ t' ∈ s, x t ≠ x t' := by
    obtain ⟨t,ht,t',ht',hne⟩ := hpvar
    refine ⟨t,ht,t',ht',fun hh => hne ?_⟩
    rw [hpmod t, hpmod t', hh]
  have hyvar : ∃ t ∈ s, ∃ t' ∈ s, y t ≠ y t' := by
    obtain ⟨t,ht,t',ht',hne⟩ := hqvar
    refine ⟨t,ht,t',ht',fun hh => hne ?_⟩
    rw [hqmod t, hqmod t', hh]
  have hterm (t : I) : (a t : L) * (w^(p*q))^(r t) *
      (w^(m*q))^(x t).val * (w^(m*p))^(y t).val = (a t : L) * w^(e t) := by
    have h := congrArg (fun k : ℕ => w^k) (he t : E t % ((m*p)*q) = e t % ((m*p)*q))
    have hpw : w^(E t) = w^(e t) := by
      simpa only [hw.eq_orderOf, pow_mod_orderOf] using h
    rw [← hpw]
    simp only [E, pow_add, pow_mul]
    ring
  have hm' : MinimalZero (fun t => (a t : L) * (w^(p*q))^(r t) *
      (w^(m*q))^(x t).val * (w^(m*p))^(y t).val) s := by
    simpa only [hterm] using hm
  exact factored_bound m p q hp hq hmp hmpq hw s a r x y hm' hxvar hyvar

#print axioms additive_support
#print axioms factored_bound
#print axioms cyclic_bound
end PathUAM.TwoPrimeProjection
