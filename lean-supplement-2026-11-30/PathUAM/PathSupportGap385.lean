import PathUAM.PathSupportGap
import PathUAM.PathShortRelations
import Mathlib.Tactic.FinCases

/-! Candidate bridges for the conductor-385 exclusion. The two local
slice conclusions are unconditional given their explicitly stated hypotheses.
The reduction of a general minimal relation to these hypotheses is separate. -/
namespace PathUAM.Conductor385
open scoped BigOperators
open PathUAM.SupportGap
open PathUAM.ShortRelations

abbrev Array35 := Fin 5 → Fin 7 → ℤ

def origin : Array35 := fun i j => if i = 0 then (if j = 0 then 1 else 0) else 0

def eval35 {L : Type*} [Field L] (w : L) (A : Array35) : L :=
  ∑ j, ∑ i, (A i j : L) * w^(7*i.val+5*j.val)

private theorem origin_eval {L : Type*} [Field L] (w : L) : eval35 w origin = 1 := by
  unfold eval35
  rw [Finset.sum_eq_single (0 : Fin 7)]
  · rw [Finset.sum_eq_single (0 : Fin 5)]
    · simp [origin]
    · intro i _ hi
      simp [origin, hi]
    · simp
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i = 0 <;> simp [origin, hi, hj]
  · simp

private theorem origin_support : supportSize origin = 1 := by
  unfold supportSize
  rw [Finset.sum_eq_single (0 : Fin 5)]
  · rw [Finset.sum_eq_single (0 : Fin 7)]
    · simp [origin]
    · intro j _ hj
      simp [origin, hj]
    · simp
  · intro i _ hi
    simp [origin, hi]
  · simp

private theorem sub_origin_zero {L : Type*} [Field L] (w : L) (A : Array35)
    (he : eval35 w A = 1) : eval35 w (fun i j => A i j - origin i j) = 0 := by
  simp only [eval35, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
  change eval35 w A - eval35 w origin = 0
  rw [he, origin_eval, sub_self]

private theorem diff_support (A B : Array35) :
    supportSize (fun i j => A i j - B i j) ≤ supportSize A + supportSize B := by
  unfold supportSize
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  by_cases h1 : A i j = 0 <;> by_cases h2 : B i j = 0 <;>
    simp [h1,h2]; split <;> decide

/-- A four-point slice of value 1 has no occupied point with nonzero
seven-coordinate. This is the local reduction 385 → 55. -/
theorem four_slice_axis {L : Type*} [Field L] [CharZero L] {w : L}
    (hw : IsPrimitiveRoot w 35) (A : Array35)
    (he : eval35 w A = 1) (hA : supportSize A = 4) :
    ∀ i j, j ≠ 0 → A i j = 0 := by
  classical
  let D : Array35 := fun i j => A i j - origin i j
  have hz : eval35 w D = 0 := sub_origin_zero w A he
  have hn : ∃ i j, D i j ≠ 0 := by
    by_contra h
    push Not at h
    have eq : A = origin := by
      funext i j
      exact sub_eq_zero.mp (h i j)
    rw [eq, origin_support] at hA
    omega
  have ha := (PathUAM.RelativeCyclotomic.two_prime_kernel_iff
    5 7 (by decide) (by decide) (by decide) hw D).mp hz
  have low := additive_nonzero 5 7 D ha hn
  change 5 ≤ supportSize D at low
  have high : supportSize D ≤ 5 := by
    have h := diff_support A origin
    rw [hA, origin_support] at h
    exact h
  have h0 : D 0 0 ≠ 0 := by
    intro h
    have le : supportSize D ≤ supportSize A := by
      unfold supportSize
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      by_cases hi : i = 0
      · subst i
        by_cases hj : j = 0
        · subst j
          simp [h]
        · simp [D, origin, hj]
      · simp [D, origin, hi]
    omega
  have flat := kernel_35_small_constant hw D hz (by omega)
  let cost (j : Fin 7) : ℕ := ∑ i : Fin 5, if D i j = 0 then 0 else 1
  have hcost (j : Fin 7) : cost j = if D 0 j = 0 then 0 else 5 := by
    calc
      cost j = ∑ _ : Fin 5, if D 0 j = 0 then 0 else 1 := by
        unfold cost
        apply Finset.sum_congr rfl
        intro i _
        rw [flat i 0 j]
      _ = _ := by split <;> simp
  have total : supportSize D = ∑ j, cost j := by
    unfold supportSize cost
    rw [Finset.sum_comm]
  intro i j hj
  by_contra h
  have hd : D 0 j ≠ 0 := by
    have hd' : D i j ≠ 0 := by
      by_cases hi : i = 0 <;> simpa [D, origin, hi, hj] using h
    rwa [flat i 0 j] at hd'
  let S := (Finset.univ : Finset (Fin 7)).erase 0
  have hjS : j ∈ S := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩
  have rest := Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hjS
  have eq := Finset.sum_erase_add (Finset.univ : Finset (Fin 7)) cost (Finset.mem_univ 0)
  change (∑ k ∈ S, cost k) + cost 0 = ∑ k, cost k at eq
  have hc0 : cost 0 = 5 := by simp [hcost, h0]
  have hcj : cost j = 5 := by simp [hcost, hd]
  omega

/-- At signed unit entries, integer absolute weight equals support count. -/
private theorem support_weight (A : Array35)
    (hb : ∀ i j, -1 ≤ A i j ∧ A i j ≤ 1) :
    (supportSize A : ℤ) = ∑ i, ∑ j, mag (A i j) := by
  unfold supportSize
  simp only [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨hl,hu⟩ := hb i j
  by_cases hz : A i j = 0
  · simp [hz]
  · have hm := mag_pos (A i j) hz
    have h1 : mag (A i j) = 1 := by
      unfold mag
      split <;> omega
    simp [hz,h1]

/-- Ten-point central slice of value 1 is impossible if the origin is
absent, coefficients are signed units or zero, and the axes are paired
under inversion. The symmetry assumptions here are only the needed
consequences of full inversion symmetry. -/
theorem central_ten_impossible {L : Type*} [Field L] [CharZero L] {w : L}
    (hw : IsPrimitiveRoot w 35) (A : Array35)
    (he : eval35 w A = 1) (h0 : A 0 0 = 0)
    (hb : ∀ i j, -1 ≤ A i j ∧ A i j ≤ 1)
    (hr1 : A 4 0 = A 1 0) (hr2 : A 3 0 = A 2 0)
    (hc1 : A 0 6 = A 0 1) (hc2 : A 0 5 = A 0 2) (hc3 : A 0 4 = A 0 3) :
    supportSize A ≠ 10 := by
  intro hs
  let D : Array35 := fun i j => A i j - origin i j
  have hz : eval35 w D = 0 := sub_origin_zero w A he
  obtain ⟨a,b,hab⟩ := (PathUAM.RelativeCyclotomic.two_prime_kernel_iff
    5 7 (by decide) (by decide) (by decide) hw D).mp hz
  have cross (i : Fin 5) (j : Fin 7) (hi : i ≠ 0) (hj : j ≠ 0) :
      A i j = A i 0 + 1 + A 0 j := by
    have h1 := hab i j
    have h2 := hab i 0
    have h3 := hab 0 j
    have h4 := hab 0 0
    simp [D, origin, hi, hj, h0] at h1 h2 h3 h4
    omega
  have wt := support_weight A hb
  rw [hs] at wt
  have total : (∑ i, ∑ j, mag (A i j)) =
      2 * sym385Weight (A 1 0 + 1) (A 2 0 + 1) (A 0 1) (A 0 2) (A 0 3) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change (mag (A 0 0) + (mag (A 0 1) + (mag (A 0 2) + (mag (A 0 3) + (mag (A 0 4) + (mag (A 0 5) + (mag (A 0 6)))))))) + ((mag (A 1 0) + (mag (A 1 1) + (mag (A 1 2) + (mag (A 1 3) + (mag (A 1 4) + (mag (A 1 5) + (mag (A 1 6)))))))) + ((mag (A 2 0) + (mag (A 2 1) + (mag (A 2 2) + (mag (A 2 3) + (mag (A 2 4) + (mag (A 2 5) + (mag (A 2 6)))))))) + ((mag (A 3 0) + (mag (A 3 1) + (mag (A 3 2) + (mag (A 3 3) + (mag (A 3 4) + (mag (A 3 5) + (mag (A 3 6)))))))) + ((mag (A 4 0) + (mag (A 4 1) + (mag (A 4 2) + (mag (A 4 3) + (mag (A 4 4) + (mag (A 4 5) + (mag (A 4 6)))))))))))) = _
    have h11 := cross 1 1 (by decide) (by decide)
    have h12 := cross 1 2 (by decide) (by decide)
    have h13 := cross 1 3 (by decide) (by decide)
    have h14 := cross 1 4 (by decide) (by decide)
    have h15 := cross 1 5 (by decide) (by decide)
    have h16 := cross 1 6 (by decide) (by decide)
    have h21 := cross 2 1 (by decide) (by decide)
    have h22 := cross 2 2 (by decide) (by decide)
    have h23 := cross 2 3 (by decide) (by decide)
    have h24 := cross 2 4 (by decide) (by decide)
    have h25 := cross 2 5 (by decide) (by decide)
    have h26 := cross 2 6 (by decide) (by decide)
    have h31 := cross 3 1 (by decide) (by decide)
    have h32 := cross 3 2 (by decide) (by decide)
    have h33 := cross 3 3 (by decide) (by decide)
    have h34 := cross 3 4 (by decide) (by decide)
    have h35 := cross 3 5 (by decide) (by decide)
    have h36 := cross 3 6 (by decide) (by decide)
    have h41 := cross 4 1 (by decide) (by decide)
    have h42 := cross 4 2 (by decide) (by decide)
    have h43 := cross 4 3 (by decide) (by decide)
    have h44 := cross 4 4 (by decide) (by decide)
    have h45 := cross 4 5 (by decide) (by decide)
    have h46 := cross 4 6 (by decide) (by decide)
    have hsub (x : ℤ) : x + 1 - 1 = x := by omega
    simp only [h11, h12, h13, h14, h15, h16, h21, h22, h23, h24, h25, h26, h31, h32, h33, h34, h35, h36, h41, h42, h43, h44, h45, h46,
      h0, mag_zero, hr1, hr2, hc1, hc2, hc3, sym385Weight, sym385Col, hsub]
    ring
  have w5 : sym385Weight (A 1 0 + 1) (A 2 0 + 1) (A 0 1) (A 0 2) (A 0 3) = 5 := by omega
  obtain ⟨ha0,ha1⟩ := hb 1 0
  obtain ⟨hb0,hb1⟩ := hb 2 0
  obtain ⟨hc0,hc1'⟩ := hb 0 1
  obtain ⟨hd0,hd1⟩ := hb 0 2
  obtain ⟨he0,he1⟩ := hb 0 3
  exact central385_no_weight5 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
    hc0 hc1' hd0 hd1 he0 he1 w5

set_option maxHeartbeats 4000000

/-- Normalized 385 case: equal value 1, total support 20, inversion-paired
slice sizes, absent central origin and signed-unit central entries.
These hypotheses force all occupied entries onto the zero seven-coordinate.
The lemma does not assume a support-size classification or a zero relation
on the full conductor; those are separate obligations of the caller. -/
theorem normalized385_axis {L : Type*} [Field L] [CharZero L] {w : L}
    (hw : IsPrimitiveRoot w 35) (A : Fin 11 → Array35)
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
    (h6 : supportSize (A 6) = supportSize (A 5)) :
    ∀ k i j, j ≠ 0 → A k i j = 0 := by
  classical
  have compare_origin (k : Fin 11) : A k = origin ∨ 4 ≤ supportSize (A k) := by
    apply equal_eval_35_singleton hw (A k) origin _ origin_support
    change eval35 w (A k) = eval35 w origin
    rw [he, origin_eval]
  have size (k : Fin 11) : supportSize (A k) = 1 ∨ 4 ≤ supportSize (A k) := by
    rcases compare_origin k with h|h
    · left
      rw [h, origin_support]
    · exact Or.inr h
  have hcenter : 4 ≤ supportSize (A 0) := by
    rcases size 0 with h|h <;> omega
  have budget : supportSize (A 0) + 2 * (supportSize (A 1) + supportSize (A 2) +
      supportSize (A 3) + supportSize (A 4) + supportSize (A 5)) = 20 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at ht
    change supportSize (A 0) + (supportSize (A 1) + (supportSize (A 2) + (supportSize (A 3) + (supportSize (A 4) + (supportSize (A 5) + (supportSize (A 6) + (supportSize (A 7) + (supportSize (A 8) + (supportSize (A 9) + (supportSize (A 10))))))))))) = 20 at ht
    omega
  have shape := support385 _ _ _ _ _ _ hcenter hp (size 1) (size 2) (size 3)
    (size 4) (size 5) budget
  have impossible := central_ten_impossible hw (A 0) (he 0) h0 hb hr1 hr2 hc1 hc2 hc3
  have small (k : Fin 11) : supportSize (A k) = 1 ∨ supportSize (A k) = 4 := by
    rcases shape with h|h
    · exact False.elim (impossible h.1)
    · rcases h with ⟨hz, hc⟩
      have s0 : supportSize (A 0) = 1 ∨ supportSize (A 0) = 4 := Or.inr hz
      have pairs :
          (supportSize (A 1) = 1 ∨ supportSize (A 1) = 4) ∧
          (supportSize (A 2) = 1 ∨ supportSize (A 2) = 4) ∧
          (supportSize (A 3) = 1 ∨ supportSize (A 3) = 4) ∧
          (supportSize (A 4) = 1 ∨ supportSize (A 4) = 4) ∧
          (supportSize (A 5) = 1 ∨ supportSize (A 5) = 4) := by
        rcases hc with h | h | h | h | h <;>
          rcases h with ⟨hu, hv, hw', hx, hy⟩
        · exact ⟨Or.inr hu, Or.inl hv, Or.inl hw', Or.inl hx, Or.inl hy⟩
        · exact ⟨Or.inl hu, Or.inr hv, Or.inl hw', Or.inl hx, Or.inl hy⟩
        · exact ⟨Or.inl hu, Or.inl hv, Or.inr hw', Or.inl hx, Or.inl hy⟩
        · exact ⟨Or.inl hu, Or.inl hv, Or.inl hw', Or.inr hx, Or.inl hy⟩
        · exact ⟨Or.inl hu, Or.inl hv, Or.inl hw', Or.inl hx, Or.inr hy⟩
      obtain ⟨s1, s2, s3, s4, s5⟩ := pairs
      have s6 : supportSize (A 6) = 1 ∨ supportSize (A 6) = 4 := by
        rw [h6]
        exact s5
      have s7 : supportSize (A 7) = 1 ∨ supportSize (A 7) = 4 := by
        rw [h7]
        exact s4
      have s8 : supportSize (A 8) = 1 ∨ supportSize (A 8) = 4 := by
        rw [h8]
        exact s3
      have s9 : supportSize (A 9) = 1 ∨ supportSize (A 9) = 4 := by
        rw [h9]
        exact s2
      have s10 : supportSize (A 10) = 1 ∨ supportSize (A 10) = 4 := by
        rw [h10]
        exact s1
      fin_cases k
      · exact s0
      · exact s1
      · exact s2
      · exact s3
      · exact s4
      · exact s5
      · exact s6
      · exact s7
      · exact s8
      · exact s9
      · exact s10
  intro k i j hj
  rcases small k with h|h
  · rcases compare_origin k with eq|low
    · rw [eq]
      by_cases hi : i = 0 <;> simp [origin, hi, hj]
    · omega
  · exact four_slice_axis hw (A k) (he k) h i j hj

#print axioms four_slice_axis
#print axioms central_ten_impossible
#print axioms normalized385_axis
end PathUAM.Conductor385
