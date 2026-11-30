import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff

/-! DP, Common reduction and Part I §3.1: minimal zero-sum decomposition
and localization. This module does not prove the cyclotomic assertion that a
minimal relation lies in a particular coset. It proves the passage from that
assertion on minimal relations to the entire array, without assuming an
inversion-invariant partition and without changing or splitting coefficients. -/
namespace PathUAM.Localization
open scoped BigOperators

variable {I G : Type*} [DecidableEq I] [AddCommGroup G]

def MinimalZero (f : I → G) (s : Finset I) : Prop :=
  s.Nonempty ∧ (∑ i ∈ s, f i) = 0 ∧
    ∀ t : Finset I, t ⊂ s → t.Nonempty → (∑ i ∈ t, f i) ≠ 0

/-- A binary tree of disjoint minimal zero-sum blocks. Its index records the
exact union of the leaves, and all leaves use the same original function f. -/
inductive Decomposition (f : I → G) : Finset I → Prop
  | empty : Decomposition f ∅
  | leaf (s : Finset I) : MinimalZero f s → Decomposition f s
  | join (s t : Finset I) : Disjoint s t → Decomposition f s →
      Decomposition f t → Decomposition f (s ∪ t)

theorem zero_complement (f : I → G) (s t : Finset I) (ht : t ⊆ s)
    (hs : (∑ i ∈ s, f i) = 0) (hz : (∑ i ∈ t, f i) = 0) :
    (∑ i ∈ s \ t, f i) = 0 := by
  have h := Finset.sum_sdiff (f := f) ht
  rw [hs, hz, add_zero] at h
  exact h

theorem decomposition_exists (f : I → G) (s : Finset I)
    (hz : (∑ i ∈ s, f i) = 0) : Decomposition f s := by
  classical
  revert hz
  refine Finset.strongInductionOn (p := fun t =>
    (∑ i ∈ t, f i) = 0 → Decomposition f t) s ?_
  intro u ih hu
  by_cases hn : u.Nonempty
  · by_cases hm : ∃ t : Finset I, t ⊂ u ∧ t.Nonempty ∧ (∑ i ∈ t, f i) = 0
    · obtain ⟨t, ht, htn, htz⟩ := hm
      have hsub : t ⊆ u := le_of_lt ht
      have hdiffsub : u \ t ⊆ u := fun _ hx => (Finset.mem_sdiff.mp hx).1
      have hdiffne : u \ t ≠ u := by
        intro he
        obtain ⟨x, hx⟩ := htn
        have hx' : x ∈ u \ t := by
          rw [he]
          exact hsub hx
        exact (Finset.mem_sdiff.mp hx').2 hx
      have hdiff : u \ t ⊂ u := lt_of_le_of_ne hdiffsub hdiffne
      have hdz := zero_complement f u t hsub hu htz
      have hj := Decomposition.join (f := f) (u \ t) t
        Finset.sdiff_disjoint (ih (u \ t) hdiff hdz) (ih t ht htz)
      rw [Finset.sdiff_union_of_subset hsub] at hj
      exact hj
    · apply Decomposition.leaf
      refine ⟨hn, hu, ?_⟩
      intro t ht htn htz
      exact hm ⟨t, ht, htn, htz⟩
  · have he : u = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    rw [he]
    exact Decomposition.empty

/-- If all minimal zero-sum blocks inside S are confined to single fibers of
label, then each fiber of the entire original sum vanishes. The label is an
abstract coset label; its number-theoretic construction is a separate task. -/
theorem decomposition_localizes {K : Type*} [DecidableEq K]
    (f : I → G) (label : I → K) (s : Finset I) (h : Decomposition f s)
    (hmono : ∀ t : Finset I, t ⊆ s → MinimalZero f t →
      ∃ k : K, ∀ i ∈ t, label i = k) (k : K) :
    (∑ i ∈ s, if label i = k then f i else 0) = 0 := by
  revert hmono
  induction h with
  | empty => intro _; simp
  | leaf t ht =>
      intro hmono
      obtain ⟨j, hj⟩ := hmono t (fun _ hi => hi) ht
      by_cases he : j = k
      · calc
          (∑ i ∈ t, if label i = k then f i else 0) = ∑ i ∈ t, f i := by
            apply Finset.sum_congr rfl
            intro i hi
            simp [hj i hi, he]
          _ = 0 := ht.2.1
      · apply Finset.sum_eq_zero
        intro i hi
        simp [hj i hi, he]
  | join a b hd ha hb iha ihb =>
      intro hmono
      have hma : ∀ t : Finset I, t ⊆ a → MinimalZero f t →
          ∃ j : K, ∀ i ∈ t, label i = j := by
        intro t ht hz
        exact hmono t (fun i hi => Finset.mem_union.mpr (Or.inl (ht hi))) hz
      have hmb : ∀ t : Finset I, t ⊆ b → MinimalZero f t →
          ∃ j : K, ∀ i ∈ t, label i = j := by
        intro t ht hz
        exact hmono t (fun i hi => Finset.mem_union.mpr (Or.inr (ht hi))) hz
      rw [Finset.sum_union hd, iha hma, ihb hmb, add_zero]

theorem zero_sum_localizes {K : Type*} [DecidableEq K]
    (f : I → G) (label : I → K) (s : Finset I)
    (hz : (∑ i ∈ s, f i) = 0)
    (hmono : ∀ t : Finset I, t ⊆ s → MinimalZero f t →
      ∃ k : K, ∀ i ∈ t, label i = k) (k : K) :
    (∑ i ∈ s, if label i = k then f i else 0) = 0 :=
  decomposition_localizes f label s (decomposition_exists f s hz) hmono k

#print axioms zero_complement
#print axioms decomposition_exists
#print axioms decomposition_localizes
#print axioms zero_sum_localizes
end PathUAM.Localization
