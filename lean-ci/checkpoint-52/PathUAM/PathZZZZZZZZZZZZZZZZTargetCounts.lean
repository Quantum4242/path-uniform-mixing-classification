import PathUAM.PathZZZZZZZZZZZZZZZTargetCancellation
import Mathlib.Data.Finset.Powerset

/-! DP I §4: target cardinality estimates. The shape hypotheses describe
coefficient signs and multiplicities; the cyclotomic classification itself
must still prove those hypotheses and count the relations. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.TargetCounts
open OddMoments FreeMoments TargetCancellation GeneralOddBudget
variable {m : ℕ}

def positive (c : Fin m → ℤ) : Finset (Fin m) := Finset.univ.filter (fun i => 0 < c i)
def negative (c : Fin m → ℤ) : Finset (Fin m) := Finset.univ.filter (fun i => c i < 0)
def doubled (c : Fin m → ℤ) : Finset (Fin m) := Finset.univ.filter (fun i => 2 ≤ c i)

def indices : Target m → Fin m × Fin m
  | .inl p => p.val
  | .inr p => p.val

private theorem diff_charge (i j : Fin m) (h : i < j) :
    charge (code (Sum.inl ⟨(i,j),h⟩)) = 0 := by
  simp [charge,OddMoments.code,unit,Pi.sub_apply,Finset.sum_sub_distrib]

private theorem sum_charge (i j : Fin m) (h : i ≤ j) :
    charge (code (Sum.inr ⟨(i,j),h⟩)) = 2 := by
  simp [charge,OddMoments.code,unit,Pi.add_apply,Finset.sum_add_distrib]

private theorem indices_inj (c : Fin m → ℤ) (k : ℕ) :
    Set.InjOn indices (↑(matched c k) : Set (Target m)) := by
  intro x hx y hy he
  change x ∈ matched c k at hx
  change y ∈ matched c k at hy
  have hqx := ((mem_matched c x k).mp hx).1
  have hqy := ((mem_matched c y k).mp hy).1
  rcases x with ⟨⟨i,j⟩,hij⟩ | ⟨⟨i,j⟩,hij⟩ <;>
    rcases y with ⟨⟨a,b⟩,hab⟩ | ⟨⟨a,b⟩,hab⟩
  · apply congrArg Sum.inl
    exact Subtype.ext he
  · rw [diff_charge] at hqx
    rw [sum_charge] at hqy
    omega
  · rw [sum_charge] at hqx
    rw [diff_charge] at hqy
    omega
  · apply congrArg Sum.inr
    exact Subtype.ext he

/-- Type I: at most the product of positive and negative support sizes. -/
theorem difference_count (c : Fin m → ℤ) (hc : charge c = 0) :
    (matched c 2).card ≤ (positive c).card * (negative c).card := by
  classical
  have hh : (matched c 2).card ≤ ((positive c).product (negative c)).card := by
    apply Finset.card_le_card_of_injOn indices
    · intro x hx
      have hq := (mem_matched c x 2).mp hx
      rcases x with ⟨⟨i,j⟩,hij⟩ | ⟨⟨i,j⟩,hij⟩
      · have hp := (diff_two_iff c i j hij).mp hq.2
        simpa [indices,positive,negative] using hp
      · have he := hq.1
        rw [sum_charge,hc] at he
        omega
    · exact indices_inj c 2
  simpa using hh

private def positiveFirst (c : Fin m → ℤ) (x : Target m) : Fin m × Fin m :=
  let p := indices x
  if 0 < c p.1 then p else p.swap

/-- A pair with exactly one cancellation contains a positive coordinate.
Move that coordinate first. The original pair is recovered by sorting, so
this is an injection into positive-support × all coordinates. -/
theorem one_hit_count (c : Fin m → ℤ) (hc : charge c = 2) :
    (matched c 1).card ≤ (positive c).card * m := by
  classical
  have hh : (matched c 1).card ≤ ((positive c).product (Finset.univ : Finset (Fin m))).card := by
    apply Finset.card_le_card_of_injOn (positiveFirst c)
    · intro x hx
      have hq := (mem_matched c x 1).mp hx
      rcases x with ⟨⟨i,j⟩,hij⟩ | ⟨⟨i,j⟩,hij⟩
      · have he := hq.1
        rw [diff_charge,hc] at he
        omega
      · have hp := sum_one_pos c i j hij hq.2
        by_cases hi : 0 < c i
        · simp [positiveFirst,indices,positive,hi]
        · have hj : 0 < c j := hp.resolve_left hi
          simp [positiveFirst,indices,positive,hi,hj]
    · intro x hx y hy he
      change x ∈ matched c 1 at hx
      change y ∈ matched c 1 at hy
      have hqx := ((mem_matched c x 1).mp hx).1
      have hqy := ((mem_matched c y 1).mp hy).1
      rcases x with ⟨⟨i,j⟩,hij⟩ | ⟨⟨i,j⟩,hij⟩
      · rw [diff_charge,hc] at hqx
        omega
      · rcases y with ⟨⟨a,b⟩,hab⟩ | ⟨⟨a,b⟩,hab⟩
        · rw [diff_charge,hc] at hqy
          omega
        · apply congrArg Sum.inr
          apply Subtype.ext
          change (i,j) = (a,b)
          by_cases hi : 0 < c i <;> by_cases ha : 0 < c a <;>
            simp [positiveFirst,indices,hi,ha] at he
          · exact Prod.ext he.1 he.2
          · have hji : j ≤ i := by simpa [← he.1,← he.2] using hab
            have h := le_antisymm hij hji
            exact Prod.ext (h.trans he.2) (h.symm.trans he.1)
          · have hji : j ≤ i := by simpa [← he.1,← he.2] using hab
            have h := le_antisymm hij hji
            exact Prod.ext (h.trans he.1) (h.symm.trans he.2)
          · exact Prod.ext he.2 he.1
  simpa using hh

private def pairSet (x : Target m) : Finset (Fin m) := {(indices x).1,(indices x).2}

/-- Two distinct, fully cancelled positive coordinates are an unordered
2-subset of the positive support. The target's orientation makes the map
injective; doubled targets are counted separately. -/
theorem two_hit_count (c : Fin m → ℤ) (hc : charge c = 2) :
    (matched c 2).card ≤ (positive c).card.choose 2 + (doubled c).card := by
  classical
  let D := (matched c 2).filter (fun x => (indices x).1 ≠ (indices x).2)
  let R := (matched c 2).filter (fun x => (indices x).1 = (indices x).2)
  have cover : matched c 2 ⊆ D ∪ R := by
    intro x hx
    by_cases h : (indices x).1 = (indices x).2 <;> simp [D,R,hx,h]
  have hD : D.card ≤ ((positive c).powersetCard 2).card := by
    apply Finset.card_le_card_of_injOn pairSet
    · intro x hx
      have hmem := Finset.mem_filter.mp hx
      have hq := (mem_matched c x 2).mp hmem.1
      rcases x with ⟨⟨i,j⟩,hij⟩ | ⟨⟨i,j⟩,hij⟩
      · have he := hq.1
        rw [diff_charge,hc] at he
        omega
      · have hn : i ≠ j := hmem.2
        have hp := (sum_two_iff c i j hij hn).mp hq.2
        apply Finset.mem_powersetCard.mpr
        constructor
        · intro a ha
          have ha' : a=i ∨ a=j := by simpa [pairSet,indices] using ha
          rcases ha' with rfl|rfl <;> simp [positive,hp.1,hp.2]
        · simp [pairSet,indices,hn]
    · intro x hx y hy he
      change x ∈ D at hx
      change y ∈ D at hy
      have hx' := Finset.mem_filter.mp hx
      have hy' := Finset.mem_filter.mp hy
      have hqx := ((mem_matched c x 2).mp hx'.1).1
      have hqy := ((mem_matched c y 2).mp hy'.1).1
      rcases x with ⟨⟨i,j⟩,hij⟩ | ⟨⟨i,j⟩,hij⟩
      · rw [diff_charge,hc] at hqx
        omega
      · rcases y with ⟨⟨a,b⟩,hab⟩ | ⟨⟨a,b⟩,hab⟩
        · rw [diff_charge,hc] at hqy
          omega
        · have hne : i ≠ j := hx'.2
          have hne' : a ≠ b := hy'.2
          have hi : i=a ∨ i=b := by
            have hi' : i ∈ pairSet (Sum.inr ⟨(i,j),hij⟩ : Target m) := by simp [pairSet,indices]
            rw [he] at hi'
            simpa [pairSet,indices] using hi'
          have hj : j=a ∨ j=b := by
            have hj' : j ∈ pairSet (Sum.inr ⟨(i,j),hij⟩ : Target m) := by simp [pairSet,indices]
            rw [he] at hj'
            simpa [pairSet,indices] using hj'
          apply congrArg Sum.inr
          apply Subtype.ext
          change (i,j) = (a,b)
          rcases hi with hi|hi <;> rcases hj with hj|hj
          · exact False.elim (hne (hi.trans hj.symm))
          · exact Prod.ext hi hj
          · have hlt := lt_of_le_of_ne hij hne
            have hba : b < a := by simpa [hi,hj] using hlt
            exact False.elim ((not_lt_of_ge hab) hba)
          · exact False.elim (hne (hi.trans hj.symm))
  have hR : R.card ≤ (doubled c).card := by
    apply Finset.card_le_card_of_injOn (fun x => (indices x).1)
    · intro x hx
      have hmem := Finset.mem_filter.mp hx
      have hq := (mem_matched c x 2).mp hmem.1
      rcases x with ⟨⟨i,j⟩,hij⟩ | ⟨⟨i,j⟩,hij⟩
      · have he := hq.1
        rw [diff_charge,hc] at he
        omega
      · have he : i=j := hmem.2
        subst j
        have hp := (double_two_iff c i).mp hq.2
        simpa [doubled,indices] using hp
    · intro x hx y hy he
      change x ∈ R at hx
      change y ∈ R at hy
      have hx' := Finset.mem_filter.mp hx
      have hy' := Finset.mem_filter.mp hy
      apply indices_inj c 2 hx'.1 hy'.1
      exact Prod.ext he (hx'.2.symm.trans (he.trans hy'.2))
  calc
    _ ≤ (D ∪ R).card := Finset.card_le_card cover
    _ ≤ D.card + R.card := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add (by simpa [Finset.card_powersetCard] using hD) hR

end PathUAM.TargetCounts
#print axioms PathUAM.TargetCounts.difference_count
#print axioms PathUAM.TargetCounts.one_hit_count
#print axioms PathUAM.TargetCounts.two_hit_count
