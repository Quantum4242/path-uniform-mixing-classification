import PathUAM.PathRepeatedFactor
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! # Reduced conductor normal form

A minimal vanishing relation is first placed in a coset of the smallest
possible cyclic subgroup. Dividing out the common step and rotating by
the common residue preserves every subsum, up to a nonzero factor.
This connects arbitrary indexed relations to the existing squarefree
conductor theorem, without assuming reducedness as an input.

The same normalization also identifies the center of an inversion-stable
coset in an odd cyclic group. The support-bound theorem for arbitrary
numbers of distinct primes is a separate obligation.
-/
namespace PathUAM.ReducedConductor
open scoped BigOperators
open PathUAM.Localization

/-- Every nonempty finite collection of exponents belongs to a coset
of a cyclic subgroup whose rescaled exponents vary modulo every prime
of its order. We choose the smallest possible positive subgroup order. -/
theorem coset_normal_form {I : Type*} [DecidableEq I]
    (n : ℕ) (hn : 0 < n) (s : Finset I) (hs : s.Nonempty) (e : I → ℕ) :
    ∃ d g r : ℕ, ∃ E : I → ℕ,
      0 < d ∧ n = g*d ∧ r < g ∧
      (∀ i ∈ s, e i = r + g * E i) ∧
      (∀ p : ℕ, p.Prime → p ∣ d →
        ∃ i ∈ s, ∃ j ∈ s, E i % p ≠ E j % p) := by
  classical
  let P (d : ℕ) : Prop := 0 < d ∧ ∃ g r : ℕ, ∃ E : I → ℕ,
    n = g*d ∧ r < g ∧ ∀ i ∈ s, e i = r + g * E i
  have hex : ∃ d, P d := by
    refine ⟨n, hn, 1, 0, e, ?_, ?_, ?_⟩
    · simp
    · decide
    · intro i _
      simp
  let d := Nat.find hex
  have hd : P d := Nat.find_spec hex
  change 0 < d ∧ ∃ g r : ℕ, ∃ E : I → ℕ,
    n = g*d ∧ r < g ∧ ∀ i ∈ s, e i = r + g * E i at hd
  obtain ⟨hdpos, g, r, E, hnd, hr, hE⟩ := hd
  refine ⟨d, g, r, E, hdpos, hnd, hr, hE, ?_⟩
  intro p hp hpd
  by_contra hvar
  push_neg at hvar
  obtain ⟨i₀, hi₀⟩ := hs
  let c := E i₀ % p
  have hc : c < p := Nat.mod_lt _ hp.pos
  obtain ⟨b, hdb⟩ := hpd
  have hb : 0 < b := by
    by_contra h
    have hb0 : b = 0 := by omega
    simp [hb0] at hdb
    omega
  have hlt : b < d := calc
    b < 2*b := by omega
    _ ≤ p*b := Nat.mul_le_mul_right b hp.two_le
    _ = d := hdb.symm
  have hnew : P b := by
    refine ⟨hb, g*p, r+g*c, fun i => E i / p, ?_, ?_, ?_⟩
    · calc
        n = g*d := hnd
        _ = (g*p)*b := by rw [hdb, mul_assoc]
    · calc
        r+g*c < g+g*c := Nat.add_lt_add_right hr _
        _ = g*(c+1) := by ring
        _ ≤ g*p := Nat.mul_le_mul_left g (by omega)
    · intro i hi
      have hmod : E i % p = c := hvar i hi i₀ hi₀
      have hdecomp : E i = p*(E i/p)+c := by
        rw [← hmod]
        exact (Nat.div_add_mod (E i) p).symm
      calc
        e i = r+g*E i := hE i hi
        _ = r+g*(p*(E i/p)+c) := congrArg (fun x : ℕ => r+g*x) hdecomp
        _ = (r+g*c)+(g*p)*(E i/p) := by ring
  exact Nat.find_min hex hlt hnew

/-- Removing a common rotation preserves every subsum's vanishing,
including subsums with their original signed rational coefficients. -/
private theorem rotated_zero_iff {I L : Type*} [DecidableEq I]
    [Field L] [CharZero L] {w : L} (hw : w ≠ 0)
    (s t : Finset I) (ht : t ⊆ s) (a : I → ℚ)
    (e E : I → ℕ) (g r : ℕ) (hE : ∀ i ∈ s, e i = r+g*E i) :
    (∑ i ∈ t, (a i : L) * w^e i) = 0 ↔
      (∑ i ∈ t, (a i : L) * (w^g)^E i) = 0 := by
  have hsum : (∑ i ∈ t, (a i : L) * w^e i) =
      w^r * (∑ i ∈ t, (a i : L) * (w^g)^E i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hE i (ht hi), pow_add, pow_mul]
    ring
  rw [hsum, mul_eq_zero]
  exact or_iff_right (pow_ne_zero _ hw)

/-- Squarefree normal form for a genuine minimal relation on distinct
nonzero root terms. The support index set and coefficients are unchanged;
all original exponents are recovered by e = r + g E. The new exponents
are distinct representatives in [0,d), vary at every prime of d, and
still form a minimal relation at the primitive d-th root w^g.
This is the localization/normalization bridge needed before applying
Conway–Jones support bounds. -/
theorem minimal_squarefree_coset {I L : Type*} [DecidableEq I]
    [Field L] [CharZero L] (n : ℕ) [NeZero n] {w : L}
    (hw : IsPrimitiveRoot w n) (s : Finset I) (a : I → ℚ) (e : I → ℕ)
    (hm : MinimalZero (fun i => (a i : L) * w^e i) s)
    (hbound : ∀ i ∈ s, e i < n)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j)
    (hnonzero : ∀ i ∈ s, (a i : L) * w^e i ≠ 0) :
    ∃ d g r : ℕ, ∃ E : I → ℕ,
      1 < d ∧ n = g*d ∧ r < g ∧ Squarefree d ∧
      (∀ i ∈ s, e i = r+g*E i) ∧
      (∀ i ∈ s, E i < d) ∧
      (∀ i ∈ s, ∀ j ∈ s, E i = E j → i = j) ∧
      IsPrimitiveRoot (w^g) d ∧
      MinimalZero (fun i => (a i : L) * (w^g)^E i) s ∧
      (∀ p : ℕ, p.Prime → p ∣ d →
        ∃ i ∈ s, ∃ j ∈ s, E i % p ≠ E j % p) := by
  have hn : 0 < n := NeZero.pos n
  obtain ⟨d,g,r,E,hd,hnd,hr,hE,hred⟩ :=
    coset_normal_form n hn s hm.1 e
  have hEb : ∀ i ∈ s, E i < d := by
    intro i hi
    by_contra h
    have hle := Nat.mul_le_mul_left g (Nat.le_of_not_gt h)
    have he := hE i hi
    have hb := hbound i hi
    omega
  have hEi : ∀ i ∈ s, ∀ j ∈ s, E i = E j → i = j := by
    intro i hi j hj heq
    apply hinj i hi j hj
    rw [hE i hi, hE j hj, heq]
  have hd1 : 1 < d := by
    by_contra h
    have he : d = 1 := by omega
    obtain ⟨i, hi⟩ := hm.1
    have hs : s = {i} := by
      ext j
      simp only [Finset.mem_singleton]
      constructor
      · intro hj
        have hi' := hEb i hi
        have hj' := hEb j hj
        exact hEi j hj i hi (by omega)
      · intro hj
        subst j
        exact hi
    have hz : (a i : L) * w^e i = 0 := by simpa [hs] using hm.2.1
    exact hnonzero i hi hz
  have hwg : IsPrimitiveRoot (w^g) d := IsPrimitiveRoot.pow hn hw hnd
  have hw0 : w ≠ 0 := hw.ne_zero (NeZero.ne n)
  have hz (t : Finset I) (ht : t ⊆ s) :=
    rotated_zero_iff hw0 s t ht a e E g r hE
  have hm' : MinimalZero (fun i => (a i : L) * (w^g)^E i) s := by
    refine ⟨hm.1, (hz s (fun _ hi => hi)).mp hm.2.1, ?_⟩
    intro t ht htn htz
    exact hm.2.2 t ht htn ((hz t (le_of_lt ht)).mpr htz)
  letI : NeZero d := ⟨Nat.ne_of_gt hd⟩
  have hsq := PathUAM.RepeatedFactor.reduced_squarefree d hwg s a E hm' hred
  exact ⟨d,g,r,E,hd1,hnd,hr,hsq,hE,hEb,hEi,hwg,hm',hred⟩

/-- If a nonempty odd cyclic coset is stable under inversion, its
common residue is zero. It suffices to have one reflected pair in the
coset. The odd-order hypothesis is essential; this does not replace
the separate signed lift at the two even-order fixed points. -/
theorem odd_coset_center {I : Type*} [DecidableEq I]
    (n g d r : ℕ) (hn : n % 2 = 1) (hnd : n = g*d) (hr : r < g)
    (s : Finset I) (hs : s.Nonempty) (e E : I → ℕ)
    (hE : ∀ i ∈ s, e i = r+g*E i)
    (href : ∀ i ∈ s, ∃ j ∈ s, e i + e j = 0 ∨ e i + e j = n) :
    r = 0 := by
  obtain ⟨i,hi⟩ := hs
  obtain ⟨j,hj,hij⟩ := href i hi
  have hodd : g % 2 = 1 := by
    have h := hn
    rw [hnd, Nat.mul_mod] at h
    by_contra hne
    have hg0 : g % 2 = 0 := by omega
    simp [hg0] at h
  have hmod (k : I) (hk : k ∈ s) : e k % g = r := by
    rw [hE k hk, Nat.add_mod]
    simp [Nat.mod_eq_of_lt hr]
  rcases hij with hzero | hsum
  · have hi' := hE i hi
    omega
  · have hdiv : (e i + e j) % g = 0 := by rw [hsum,hnd]; simp
    rw [Nat.add_mod, hmod i hi, hmod j hj] at hdiv
    obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero hdiv
    have hklt : k < 2 := by
      by_contra h
      have hkge : 2 ≤ k := by omega
      have hle := Nat.mul_le_mul_left g hkge
      omega
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with h0 | h1
    · simp [h0] at hk
      omega
    · simp [h1] at hk
      omega

#print axioms coset_normal_form
#print axioms minimal_squarefree_coset
#print axioms odd_coset_center
end PathUAM.ReducedConductor
