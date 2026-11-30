import PathUAM.PathRelativeCyclotomic

/-! Candidate module: two-prime kernel support and slice comparison.
This file is NOT kernel-verified. It is intentionally staged outside the
original project until local compilation and axiom audit succeed. -/
namespace PathUAM.SupportGap
open scoped BigOperators

def supportSize {p q : ℕ} (A : Fin p → Fin q → ℤ) : ℕ :=
  ∑ i, ∑ j, if A i j = 0 then 0 else 1

/-- Distinct row parameters force at least q occupied cells, since
in each column the two selected entries cannot both be zero. -/
theorem row_variation_lower (p q : ℕ) (A : Fin p → Fin q → ℤ)
    (a : Fin p → ℤ) (b : Fin q → ℤ) (hab : ∀ i j, A i j = a i + b j)
    (i k : Fin p) (hik : a i ≠ a k) : q ≤ supportSize A := by
  classical
  let cost (i : Fin p) := ∑ j, if A i j = 0 then 0 else 1
  change q ≤ ∑ i, cost i
  have hne : i ≠ k := by
    intro h
    exact hik (congrArg a h)
  have pair : q ≤ cost i + cost k := by
    unfold cost
    rw [← Finset.sum_add_distrib]
    calc
      q = ∑ _ : Fin q, 1 := by simp
      _ ≤ _ := ?_
    apply Finset.sum_le_sum
    intro j _
    by_cases hz : A i j = 0
    · have hk : A k j ≠ 0 := by
        intro h
        apply hik
        rw [hab] at hz h
        omega
      simp [hz,hk]
    · simp [hz]
  let S := (Finset.univ : Finset (Fin p)).erase i
  have hk : k ∈ S := Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ _⟩
  have hrest := Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hk
  have eq1 := Finset.sum_erase_add (Finset.univ : Finset (Fin p)) cost (Finset.mem_univ i)
  change (∑ x ∈ S, cost x) + cost i = ∑ x, cost x at eq1
  have hq : q ≤ ∑ x, cost x := by omega
  exact hq

/-- Every nonzero additive array has at least min(p,q) occupied cells.
Unlike SupportBound.two_prime, no variation along both axes is assumed. -/
theorem additive_nonzero (p q : ℕ) (A : Fin p → Fin q → ℤ)
    (ha : ∃ a : Fin p → ℤ, ∃ b : Fin q → ℤ, ∀ i j, A i j = a i + b j)
    (hn : ∃ i j, A i j ≠ 0) : min p q ≤ supportSize A := by
  classical
  obtain ⟨a,b,hab⟩ := ha
  let cost (i : Fin p) := ∑ j, if A i j = 0 then 0 else 1
  change min p q ≤ ∑ i, cost i
  by_cases flat : ∀ i k, a i = a k
  · obtain ⟨i₀,j₀,h₀⟩ := hn
    have nonzero (i : Fin p) : A i j₀ ≠ 0 := by
      intro hz
      apply h₀
      calc
        A i₀ j₀ = a i₀ + b j₀ := hab i₀ j₀
        _ = a i + b j₀ := by rw [flat i₀ i]
        _ = A i j₀ := (hab i j₀).symm
        _ = 0 := hz
    have lower (i : Fin p) : 1 ≤ cost i := by
      have h := Finset.single_le_sum (f := fun j : Fin q => if A i j = 0 then 0 else 1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₀)
      simpa [cost, nonzero i] using h
    calc
      min p q ≤ p := min_le_left _ _
      _ = ∑ _ : Fin p, 1 := by simp
      _ ≤ ∑ i, cost i := Finset.sum_le_sum (fun i _ => lower i)
  · push Not at flat
    obtain ⟨i,k,hik⟩ := flat
    exact (min_le_right p q).trans (row_variation_lower p q A a b hab i k hik)

/-- Two distinct slices of equal cyclotomic value must jointly contain
at least min(p,q) occupied cells. -/
theorem equal_eval_gap (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hc : p.Coprime q)
    {L : Type*} [Field L] [CharZero L] {w : L} (hw : IsPrimitiveRoot w (p*q))
    (A B : Fin p → Fin q → ℤ)
    (he : (∑ j, ∑ i, (A i j : L) * w^(q*i.val+p*j.val)) =
      ∑ j, ∑ i, (B i j : L) * w^(q*i.val+p*j.val)) (hne : A ≠ B) :
    min p q ≤ supportSize A + supportSize B := by
  classical
  let D := fun i j => A i j - B i j
  have hz : (∑ j, ∑ i, (D i j : L) * w^(q*i.val+p*j.val)) = 0 := by
    simp only [D, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
    exact he
  have hd : ∃ i j, D i j ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hne
    funext i j
    exact sub_eq_zero.mp (hn i j)
  have low := additive_nonzero p q D
    ((PathUAM.RelativeCyclotomic.two_prime_kernel_iff p q hp hq hc hw D).mp hz) hd
  have high : supportSize D ≤ supportSize A + supportSize B := by
    unfold supportSize
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    by_cases h1 : A i j = 0 <;> by_cases h2 : B i j = 0 <;>
      simp [D,h1,h2]; split <;> decide
  exact low.trans high

/-- In a conductor-35 slice, if its value agrees with a singleton slice,
then it is that same array or has at least four occupied cells. This is
one of the inputs to ShortRelations.support385. -/
theorem equal_eval_35_singleton {L : Type*} [Field L] [CharZero L]
    {w : L} (hw : IsPrimitiveRoot w 35) (A B : Fin 5 → Fin 7 → ℤ)
    (he : (∑ j, ∑ i, (A i j : L) * w^(7*i.val+5*j.val)) =
      ∑ j, ∑ i, (B i j : L) * w^(7*i.val+5*j.val))
    (hB : supportSize B = 1) : A = B ∨ 4 ≤ supportSize A := by
  by_cases h : A = B
  · exact Or.inl h
  · right
    have hl := equal_eval_gap 5 7 (by decide) (by decide) (by decide) hw A B he h
    change 5 ≤ supportSize A + supportSize B at hl
    omega

/-- A zero relation on 5 by 7 coordinates with fewer than seven
occupied positions is constant along the five-coordinate, hence is
supported on whole five-cycles. -/
theorem kernel_35_small_constant {L : Type*} [Field L] [CharZero L]
    {w : L} (hw : IsPrimitiveRoot w 35) (A : Fin 5 → Fin 7 → ℤ)
    (hz : (∑ j, ∑ i, (A i j : L) * w^(7*i.val+5*j.val)) = 0)
    (hsmall : supportSize A < 7) : ∀ i k j, A i j = A k j := by
  obtain ⟨a,b,hab⟩ := (PathUAM.RelativeCyclotomic.two_prime_kernel_iff
    5 7 (by decide) (by decide) (by decide) hw A).mp hz
  intro i k j
  by_contra h
  have hne : a i ≠ a k := by
    intro he
    exact h (by rw [hab i j, hab k j, he])
  have hlow := row_variation_lower 5 7 A a b hab i k hne
  omega

/-- Counting lemma for the general support induction. Each active slice
costs at least one cell. Two selected distinct slices can contribute their
full combined cost in addition to the active count, losing at most two. -/
theorem two_fibers_budget {I : Type*} [Fintype I] [DecidableEq I]
    (active cost : I → ℕ) (ha : ∀ i, active i ≤ 1)
    (hc : ∀ i, active i ≤ cost i) (u v : I) (huv : u ≠ v) :
    (∑ i, active i) + cost u + cost v ≤ (∑ i, cost i) + 2 := by
  let S := (Finset.univ : Finset I).erase u
  have hv : v ∈ S := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ _⟩
  have rest := Finset.sum_le_sum (s := S.erase v) (fun i _ => hc i)
  have a1 := Finset.sum_erase_add (Finset.univ : Finset I) active (Finset.mem_univ u)
  have a2 := Finset.sum_erase_add S active hv
  have c1 := Finset.sum_erase_add (Finset.univ : Finset I) cost (Finset.mem_univ u)
  have c2 := Finset.sum_erase_add S cost hv
  change (∑ i ∈ S, active i) + active u = ∑ i, active i at a1
  change (∑ i ∈ S, cost i) + cost u = ∑ i, cost i at c1
  have h1 := ha u
  have h2 := ha v
  omega

#print axioms row_variation_lower
#print axioms additive_nonzero
#print axioms equal_eval_gap
#print axioms equal_eval_35_singleton
#print axioms kernel_35_small_constant
#print axioms two_fibers_budget
end PathUAM.SupportGap
