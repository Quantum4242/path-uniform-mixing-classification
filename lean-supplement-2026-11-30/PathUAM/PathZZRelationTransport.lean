import PathUAM.PathZZCyclicBudget
import PathUAM.PathZReducedConductor
import PathUAM.PathAntipodal

/-! # Transport of short relations

The conductor normal form is indexed by the original support. The cyclic
support theorem instead takes a full integer array. This module transports
between these representations without splitting coefficients or changing
minimality. We also isolate the exact no-collision condition for the
positive-mode spectral lift and the algebraic sign removal at even order.
-/
namespace PathUAM.RelationTransport
open scoped BigOperators
open PathUAM.Localization

set_option maxHeartbeats 4000000

/-- An injective relabeling of a finite support preserves every minimal
vanishing relation. The target function agrees on the original support. -/
theorem minimal_image {I J G : Type*} [DecidableEq I] [DecidableEq J]
    [AddCommGroup G] (s : Finset I) (E : I → J) (f : I → G) (F : J → G)
    (hi : ∀ a ∈ s, ∀ b ∈ s, E a = E b → a = b)
    (hf : ∀ i ∈ s, F (E i) = f i) (hm : MinimalZero f s) :
    MinimalZero F (s.image E) := by
  classical
  have hsum (u : Finset I) (hu : u ⊆ s) :
      (∑ j ∈ u.image E, F j) = ∑ i ∈ u, f i := by
    rw [Finset.sum_image (fun a ha b hb h => hi a (hu ha) b (hu hb) h)]
    exact Finset.sum_congr rfl (fun i hi' => hf i (hu hi'))
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨i,hi'⟩ := hm.1
    exact ⟨E i, Finset.mem_image.mpr ⟨i,hi',rfl⟩⟩
  · rw [hsum s (fun _ h => h)]
    exact hm.2.1
  · intro t ht htn htz
    let u := s.filter (fun i => E i ∈ t)
    have hu : u ⊆ s := Finset.filter_subset _ _
    have hEq : u.image E = t := by
      ext j
      constructor
      · intro hj
        obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hj
        exact (Finset.mem_filter.mp hi').2
      · intro hj
        obtain ⟨i,hi',he⟩ := Finset.mem_image.mp ((le_of_lt ht) hj)
        exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi',by simpa only [he] using hj⟩,he⟩
    have hproper : u ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨hu, by
      intro h
      have h' : s.image E = t := by simpa only [h] using hEq
      exact (ne_of_lt ht) h'.symm⟩
    have hun : u.Nonempty := by
      obtain ⟨j,hj⟩ := htn
      rw [← hEq] at hj
      obtain ⟨i,hi',_⟩ := Finset.mem_image.mp hj
      exact ⟨i,hi'⟩
    apply hm.2.2 u hproper hun
    rw [← hsum u hu, hEq]
    exact htz

/-- Place integer coefficients on the canonical cyclic representatives,
with zeros outside the support and exactly the original coefficients on it. -/
theorem cyclic_array {I L : Type*} [DecidableEq I] [Field L] [CharZero L]
    (d : ℕ) (hd : 0 < d) (w : L) (s : Finset I) (a : I → ℤ) (e : I → ℕ)
    (hbound : ∀ i ∈ s, e i < d)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j)
    (hm : MinimalZero (fun i => (a i : L) * w^e i) s) :
    ∃ c : Fin d → ℤ, ∃ S : Finset (Fin d),
      S.card = s.card ∧ (∀ t ∉ S, c t = 0) ∧
      MinimalZero (fun t => (c t : L) * w^t.val) S ∧
      (∀ i ∈ s, ∃ t ∈ S, t.val = e i ∧ c t = a i) := by
  classical
  let E (i : I) : Fin d := ⟨e i % d, Nat.mod_lt _ hd⟩
  have hE (i : I) (hi : i ∈ s) : (E i).val = e i := Nat.mod_eq_of_lt (hbound i hi)
  have hEi (i : I) (hi : i ∈ s) (j : I) (hj : j ∈ s) (h : E i = E j) : i = j := by
    apply hinj i hi j hj
    exact (hE i hi).symm.trans ((congrArg Fin.val h).trans (hE j hj))
  let S := s.image E
  let c (t : Fin d) : ℤ := if h : ∃ i ∈ s, E i = t then a h.choose else 0
  have hc (i : I) (hi : i ∈ s) : c (E i) = a i := by
    have h : ∃ j ∈ s, E j = E i := ⟨i,hi,rfl⟩
    change (if h' : ∃ j ∈ s, E j = E i then a h'.choose else 0) = a i
    rw [dite_eq_left h]
    exact congrArg a (hEi h.choose h.choose_spec.1 i hi h.choose_spec.2)
  refine ⟨c,S,?_,?_,?_,?_⟩
  · exact Finset.card_image_of_injOn (fun i hi j hj h => hEi i hi j hj h)
  · intro t ht
    have hn : ¬ ∃ i ∈ s, E i = t := fun h => ht (Finset.mem_image.mpr h)
    simp [c, hn]
  · apply minimal_image s E (fun i => (a i : L) * w^e i)
      (fun t => (c t : L) * w^t.val) hEi
    · intro i hi
      rw [hc i hi, hE i hi]
    · exact hm
  · intro i hi
    exact ⟨E i, Finset.mem_image.mpr ⟨i,hi,rfl⟩, hE i hi,hc i hi⟩

/-- The three-prime bound now accepts the original indexed integer relation,
not an assumed CRT or cyclic array. All variation witnesses are transported. -/
theorem indexed_triple_bound {I L : Type*} [DecidableEq I] [Field L] [CharZero L]
    (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p.Coprime q) (hc : (p*q).Coprime r) {w : L}
    (hw : IsPrimitiveRoot w ((p*q)*r)) (s : Finset I) (a : I → ℤ) (e : I → ℕ)
    (hbound : ∀ i ∈ s, e i < (p*q)*r)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j)
    (hm : MinimalZero (fun i => (a i : L) * w^e i) s)
    (hpv : ∃ i ∈ s, ∃ j ∈ s, e i % p ≠ e j % p)
    (hqv : ∃ i ∈ s, ∃ j ∈ s, e i % q ≠ e j % q)
    (hrv : ∃ i ∈ s, ∃ j ∈ s, e i % r ≠ e j % r) : p+q+r ≤ s.card+4 := by
  obtain ⟨c,S,hcard,hout,hm',hrep⟩ := cyclic_array ((p*q)*r)
    (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos) w s a e hbound hinj hm
  have vary (m : ℕ) (hv : ∃ i ∈ s, ∃ j ∈ s, e i % m ≠ e j % m) :
      ∃ x ∈ S, ∃ y ∈ S, x.val % m ≠ y.val % m := by
    obtain ⟨i,hi,j,hj,h⟩ := hv
    obtain ⟨x,hx,he,_⟩ := hrep i hi
    obtain ⟨y,hy,hf,_⟩ := hrep j hj
    exact ⟨x,hx,y,hy,by simpa only [he,hf] using h⟩
  have h := PathUAM.CyclicBudget.triple_cyclic p q r hp hq hr hpq hc hw c S hout hm'
    (vary p hpv) (vary q hqv) (vary r hrv)
  rwa [hcard] at h

/-- Representatives of the spectral lift ±r in the order-2q cyclic group.
For 0 < 2r < q, their images modulo q are r and q-r, respectively. -/
def spectralExponent (q r : ℕ) (negative : Bool) : ℕ :=
  if negative then 2*q-r else r

theorem spectral_residue (q r : ℕ) (hr : 0 < r) (h : 2*r < q) (b : Bool) :
    spectralExponent q r b % q = if b then q-r else r := by
  cases b
  · simpa [spectralExponent] using Nat.mod_eq_of_lt (show r < q by omega)
  · have he : 2*q-r = q+(q-r) := by omega
    have hb : q-r < q := by omega
    simp [spectralExponent, he, Nat.mod_eq_of_lt hb]

/-- The positive-mode lift has no antipodal collisions; this is the
specific spectral condition needed before absorbing a factor of two. -/
theorem spectral_no_collision (q r t : ℕ) (hr : 0 < r) (ht : 0 < t)
    (hqr : 2*r < q) (hqt : 2*t < q) (b c : Bool)
    (h : spectralExponent q r b % q = spectralExponent q t c % q) :
    r = t ∧ b = c := by
  rw [spectral_residue q r hr hqr b, spectral_residue q t ht hqt c] at h
  cases b <;> cases c <;> simp at h ⊢ <;> omega

/-- For odd m the sign of a power of a primitive 2m-root can be absorbed
into its coefficient, using a primitive m-root w². The exponent is made
even by adding m when necessary, then divided by two. -/
theorem odd_signed_term {L : Type*} [Field L] [CharZero L]
    (m : ℕ) (hm : 0 < m) (hodd : m % 2 = 1) {w : L}
    (hw : IsPrimitiveRoot w (m*2)) (a : ℤ) (e : ℕ) :
    (a : L) * w^e =
      ((if e % 2 = 0 then a else -a : ℤ) : L) *
        (w^2)^((e + if e % 2 = 0 then 0 else m)/2) := by
  by_cases he : e % 2 = 0
  · simp only [ite_eq_left he, add_zero]
    rw [← pow_mul, show 2*(e/2) = e by omega]
  · simp only [ite_eq_right he, Int.cast_neg]
    have htwo : 2*((e+m)/2) = e+m := by omega
    rw [← pow_mul, htwo, pow_add, PathUAM.Antipodal.half_turn m hm hw]
    ring

/-- Remove the factor two from a reduced even-order relation. Under the
explicit residue-injectivity hypothesis, the new exponents are distinct;
coefficient magnitudes, minimality, and variation at every odd divisor
are all preserved. No term is merged or discarded. -/
theorem odd_signed_relation {I L : Type*} [DecidableEq I] [Field L] [CharZero L]
    (m : ℕ) (hm : 0 < m) (hodd : m % 2 = 1) {w : L}
    (hw : IsPrimitiveRoot w (m*2)) (s : Finset I) (a : I → ℤ) (e : I → ℕ)
    (hmin : MinimalZero (fun i => (a i : L) * w^e i) s)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, e i % m = e j % m → i = j) :
    ∃ b : I → ℤ, ∃ E : I → ℕ,
      IsPrimitiveRoot (w^2) m ∧
      (∀ i, (b i).natAbs = (a i).natAbs) ∧
      (∀ i ∈ s, E i < m) ∧
      (∀ i ∈ s, ∀ j ∈ s, E i = E j → i = j) ∧
      MinimalZero (fun i => (b i : L) * (w^2)^E i) s ∧
      (∀ p : ℕ, p ∣ m → (∃ i ∈ s, ∃ j ∈ s, e i % p ≠ e j % p) →
        ∃ i ∈ s, ∃ j ∈ s, E i % p ≠ E j % p) := by
  let D (i : I) := (e i + if e i % 2 = 0 then 0 else m)/2
  let E (i : I) := D i % m
  let b (i : I) : ℤ := if e i % 2 = 0 then a i else -a i
  have hroot : IsPrimitiveRoot (w^2) m :=
    IsPrimitiveRoot.pow (Nat.mul_pos hm (by decide)) hw (by omega)
  have hmod (i : I) : 2 * E i ≡ e i [MOD m] := by
    have hDE : E i ≡ D i [MOD m] := Nat.mod_modEq _ _
    have hD : 2 * D i ≡ e i [MOD m] := by
      by_cases h : e i % 2 = 0
      · have he : 2 * D i = e i := by
          simp only [D, ite_eq_left h, add_zero]
          omega
        rw [he]
      · have he : 2 * D i = e i + m := by
          simp only [D, ite_eq_right h]
          omega
        rw [he]
        simp [Nat.ModEq]
    exact (hDE.mul_left 2).trans hD
  have hterm (i : I) : (b i : L) * (w^2)^E i = (a i : L) * w^e i := by
    have hpow : (w^2)^E i = (w^2)^D i := by
      change (w^2)^(D i % m) = (w^2)^D i
      rw [hroot.eq_orderOf, pow_mod_orderOf]
    rw [hpow]
    exact (odd_signed_term m hm hodd hw (a i) (e i)).symm
  refine ⟨b,E,hroot,?_,?_,?_,?_,?_⟩
  · intro i
    by_cases h : e i % 2 = 0 <;> simp [b,h]
  · intro i _
    exact Nat.mod_lt _ hm
  · intro i hi j hj he
    apply hinj i hi j hj
    have h₁ := hmod i
    have h₂ := hmod j
    rw [he] at h₁
    exact h₁.symm.trans h₂
  · have hf : (fun i => (b i : L) * (w^2)^E i) =
        (fun i => (a i : L) * w^e i) := funext hterm
    rw [hf]
    exact hmin
  · intro p hp hv
    obtain ⟨i,hi,j,hj,hne⟩ := hv
    refine ⟨i,hi,j,hj,?_⟩
    intro he
    have he' : E i ≡ E j [MOD p] := he
    have h₁ := (hmod i).of_dvd hp
    have h₂ := (hmod j).of_dvd hp
    exact hne (h₁.symm.trans ((he'.mul_left 2).trans h₂))

/-- Residue injectivity survives removal of a common rotation and step.
When n = 2*g*m, no collision modulo n/2 implies no collision modulo m
in the normalized exponents. This is needed before odd_signed_relation. -/
theorem reduced_no_collision {I : Type*} [DecidableEq I]
    (g m r : ℕ) (s : Finset I) (e E : I → ℕ)
    (hE : ∀ i ∈ s, e i = r+g*E i)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, e i % (g*m) = e j % (g*m) → i = j) :
    ∀ i ∈ s, ∀ j ∈ s, E i % m = E j % m → i = j := by
  intro i hi j hj he
  have hm : E i ≡ E j [MOD m] := he
  have h := (hm.mul_left' g).add_left r
  apply hinj i hi j hj
  rw [hE i hi, hE j hj]
  exact h

#print axioms minimal_image
#print axioms cyclic_array
#print axioms indexed_triple_bound
#print axioms spectral_residue
#print axioms spectral_no_collision
#print axioms odd_signed_term
#print axioms odd_signed_relation
#print axioms reduced_no_collision
end PathUAM.RelationTransport
