import PathUAM.PathSupportGap385
import PathUAM.PathLocalization
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff

/-! Candidate bridges from a large minimal block to conductor exclusion.
The normalized slice hypotheses remain explicit: this is not yet the
full reduction from a path spectral relation. -/
namespace PathUAM.ConductorBridge
open scoped BigOperators
open PathUAM.Conductor385
open PathUAM.SupportGap

/-- A zero-sum block of size at least 19 inside a zero relation with at
most 20 nonzero terms exhausts the relation. The complementary sum
cannot consist of a single nonzero term. No symmetry of a partition
into minimal blocks is assumed. -/
theorem large_block_exhausts {I G : Type*} [DecidableEq I] [AddCommGroup G]
    (f : I → G) (s t : Finset I) (ht : t ⊆ s)
    (hs : (∑ i ∈ s, f i) = 0) (hz : (∑ i ∈ t, f i) = 0)
    (hne : ∀ i ∈ s, f i ≠ 0) (hsmall : s.card ≤ 20)
    (hlarge : 19 ≤ t.card) : t = s := by
  have hcomp := PathUAM.Localization.zero_complement f s t ht hs hz
  have hc := Finset.card_sdiff_add_card_eq_card ht
  have hle : (s \ t).card ≤ 1 := by omega
  by_cases he : (s \ t).card = 0
  · have he' := Finset.card_eq_zero.mp he
    apply le_antisymm ht
    intro i hi
    by_contra hn
    have hh : i ∈ s \ t := Finset.mem_sdiff.mpr ⟨hi, hn⟩
    simpa [he'] using hh
  · have ho : (s \ t).card = 1 := by omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp ho
    have hm : i ∈ s \ t := by rw [hi]; simp
    have hfi : f i = 0 := by simpa [hi] using hcomp
    exact False.elim (hne i (Finset.mem_sdiff.mp hm).1 hfi)

/-- A finite set closed under a fixed-point-free involution has even
cardinality. This works for both symmetric and antisymmetric nonzero
supports, without selecting an invariant minimal-block decomposition. -/
theorem paired_card_even {I : Type*} [DecidableEq I]
    (τ : I → I) (hinv : Function.Involutive τ) (s : Finset I)
    (hclosed : ∀ i ∈ s, τ i ∈ s) (hfixed : ∀ i ∈ s, τ i ≠ i) :
    s.card % 2 = 0 := by
  revert hclosed hfixed
  refine Finset.strongInductionOn (p := fun u =>
    (∀ i ∈ u, τ i ∈ u) → (∀ i ∈ u, τ i ≠ i) → u.card % 2 = 0) s ?_
  intro u ih hcl hfx
  by_cases hn : u.Nonempty
  · obtain ⟨a, ha⟩ := hn
    have hb : τ a ∈ u := hcl a ha
    have hba : τ a ≠ a := hfx a ha
    let v := u.erase a
    have hb' : τ a ∈ v := Finset.mem_erase.mpr ⟨hba, hb⟩
    let w := v.erase (τ a)
    have hwsub : w ⊆ u := fun i hi =>
      (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2
    have haw : a ∉ w := by
      intro hh
      exact (Finset.mem_erase.mp (Finset.mem_erase.mp hh).2).1 rfl
    have hwlt : w ⊂ u := lt_of_le_of_ne hwsub (fun h => haw (h.symm ▸ ha))
    have hwcl : ∀ i ∈ w, τ i ∈ w := by
      intro i hi
      have hi' := Finset.mem_erase.mp hi
      have hi'' := Finset.mem_erase.mp hi'.2
      apply Finset.mem_erase.mpr
      refine ⟨?_, Finset.mem_erase.mpr ⟨?_, hcl i hi''.2⟩⟩
      · intro h
        exact hi''.1 (hinv.injective h)
      · intro h
        have he := congrArg τ h
        rw [hinv i] at he
        exact hi'.1 he
    have heven := ih w hwlt hwcl (fun i hi => hfx i (hwsub hi))
    have hc1 := Finset.card_erase_add_one ha
    have hc2 := Finset.card_erase_add_one hb'
    change v.card + 1 = u.card at hc1
    change w.card + 1 = v.card at hc2
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

/-- Saturation of the weight budget: an even support of size at least 19,
with positive integer costs totaling at most 20, has exactly 20 points
and every occupied point has cost one. -/
theorem budget20_unit {I : Type*} [DecidableEq I]
    (s : Finset I) (weight : I → ℕ) (hpos : ∀ i ∈ s, 1 ≤ weight i)
    (hweight : (∑ i ∈ s, weight i) ≤ 20) (hlarge : 19 ≤ s.card)
    (heven : s.card % 2 = 0) : s.card = 20 ∧ ∀ i ∈ s, weight i = 1 := by
  have hle : s.card ≤ ∑ i ∈ s, weight i := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum hpos
  have hc : s.card = 20 := by omega
  refine ⟨hc, ?_⟩
  intro i hi
  have hr : (s.erase i).card ≤ ∑ j ∈ s.erase i, weight j := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum (fun j hj => hpos j (Finset.mem_erase.mp hj).2)
  have hcard := Finset.card_erase_add_one hi
  have hsum := Finset.sum_erase_add s weight hi
  have hp := hpos i hi
  omega

/-- Triple CRT exponents. Each coordinate multiplies the complementary
factor of 385 = 5*7*11. Reduction modulo 385 does not affect residues
modulo 7. -/
def exponent385 (k : Fin 11) (i : Fin 5) (j : Fin 7) : ℕ :=
  (35*k.val + 77*i.val + 55*j.val) % 385

/-- Vanishing of the seven-coordinate means the exponent lies in the
subgroup of multiples of seven. Hence it cannot vary modulo seven. -/
theorem axis_not_reduced (A : Fin 11 → Array35)
    (haxis : ∀ k i j, j ≠ 0 → A k i j = 0) :
    ∀ k i j, A k i j ≠ 0 → exponent385 k i j % 7 = 0 := by
  intro k i j hn
  have hj : j = 0 := by
    by_contra h
    exact hn (haxis k i j h)
  subst j
  change (35*k.val + 77*i.val + 55*0) % 385 % 7 = 0
  omega

/-- The normalized 385 configuration contradicts the necessary reduced
order condition at prime seven. All the normalized hypotheses are the
actual inputs of the previously kernel-checked normalized385_axis. -/
theorem normalized385_not_reduced {L : Type*} [Field L] [CharZero L]
    {w : L} (hw : IsPrimitiveRoot w 35) (A : Fin 11 → Array35)
    (he : ∀ k, eval35 w (A k) = 1)
    (ht : (∑ k, supportSize (A k)) = 20)
    (hp : supportSize (A 0) % 2 = 0)
    (h0 : A 0 0 0 = 0)
    (hb : ∀ i j, -1 ≤ A 0 i j ∧ A 0 i j ≤ 1)
    (hr1 : A 0 4 0 = A 0 1 0) (hr2 : A 0 3 0 = A 0 2 0)
    (hc1 : A 0 0 6 = A 0 0 1) (hc2 : A 0 0 5 = A 0 0 2)
    (hc3 : A 0 0 4 = A 0 0 3)
    (h10 : supportSize (A 10) = supportSize (A 1))
    (h9 : supportSize (A 9) = supportSize (A 2))
    (h8 : supportSize (A 8) = supportSize (A 3))
    (h7 : supportSize (A 7) = supportSize (A 4))
    (h6 : supportSize (A 6) = supportSize (A 5))
    (hreduced : ∃ k i j, A k i j ≠ 0 ∧
      ∃ l a b, A l a b ≠ 0 ∧ exponent385 k i j % 7 ≠ exponent385 l a b % 7) : False := by
  have haxis := normalized385_axis hw A he ht hp h0 hb hr1 hr2 hc1 hc2 hc3 h10 h9 h8 h7 h6
  have hz := axis_not_reduced A haxis
  obtain ⟨k,i,j,ha,l,a,b,hb',hne⟩ := hreduced
  exact hne ((hz k i j ha).trans (hz l a b hb').symm)

#print axioms large_block_exhausts
#print axioms paired_card_even
#print axioms budget20_unit
#print axioms axis_not_reduced
#print axioms normalized385_not_reduced
end PathUAM.ConductorBridge
