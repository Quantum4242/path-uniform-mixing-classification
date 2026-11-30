import PathUAM.PathRelativeCyclotomic

namespace PathUAM.SupportBound
open scoped BigOperators

/-- The two-prime Conway–Jones count in product coordinates. If both row
and column profiles vary, two distinct rows jointly cover every column,
and each remaining row contributes at least one further nonzero cell. -/
theorem two_prime (p r : ℕ) (hp : p.Prime) (hr : r.Prime) (h : p.Coprime r)
    {L : Type*} [Field L] [CharZero L] {w : L} (hw : IsPrimitiveRoot w (p*r))
    (A : Fin p → Fin r → ℤ)
    (hz : (∑ j, ∑ i, (A i j : L) * w ^ (r*i.val + p*j.val)) = 0)
    (rows : ∃ i k j, A i j ≠ A k j) (cols : ∃ j l i, A i j ≠ A i l) :
    p + r ≤ (∑ i, ∑ j, if A i j = 0 then 0 else 1) + 2 := by
  obtain ⟨a,b,hab⟩ := (PathUAM.RelativeCyclotomic.two_prime_kernel_iff p r hp hr h hw A).mp hz
  obtain ⟨i,k,j₀,hrw⟩ := rows
  obtain ⟨j,l,i₀,hcl⟩ := cols
  have hik : i ≠ k := by rintro rfl; exact hrw rfl
  have ha : a i ≠ a k := by intro he; exact hrw (by simp [hab,he])
  have hb : b j ≠ b l := by intro he; exact hcl (by simp [hab,he])
  let cost (x : Fin p) := ∑ y, if A x y = 0 then 0 else 1
  have hevery (x : Fin p) : 1 ≤ cost x := by
    have pick (y : Fin r) (hy : A x y ≠ 0) : 1 ≤ cost x := by
      have H := Finset.single_le_sum (f := fun z => if A x z = 0 then 0 else 1)
        (fun z _ => Nat.zero_le _) (Finset.mem_univ y)
      simpa [cost,hy] using H
    by_cases hj : A x j = 0
    · apply pick l
      intro hl
      apply hb
      rw [hab] at hj hl
      omega
    · exact pick j hj
  have hpair : r ≤ cost i + cost k := by
    unfold cost
    rw [← Finset.sum_add_distrib]
    calc r = ∑ _ : Fin r, 1 := by simp
         _ ≤ _ := ?_
    apply Finset.sum_le_sum
    intro y _
    by_cases hy : A i y = 0
    · have hk : A k y ≠ 0 := by
        intro he
        apply ha
        rw [hab] at hy he
        omega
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
  change p + r ≤ (∑ x, cost x) + 2
  omega

end PathUAM.SupportBound
#print axioms PathUAM.SupportBound.two_prime

