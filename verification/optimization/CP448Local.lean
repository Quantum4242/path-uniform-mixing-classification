import CP445State

open scoped BigOperators Polynomial
open PathUAM.EvenFiniteInteger PathUAM.EvenFourier PathUAM.EvenHistogramRead
open CP445State

namespace CP448Local

noncomputable def val (n : ℕ) (s : State) : ℤ :=
  Polynomial.eval (n : ℤ) (sem s)

noncomputable def termVal (n : ℕ) (t : Term) : ℤ :=
  (t.2.1+t.2.2*(n:ℤ))*val n t.1

theorem terms_supported (s : State) (d : Bool) (ds : List Bool)
    (hs : CP444Support.Supported s.h s.K) (t : Term) (ht : t ∈ terms s d ds) :
    CP444Support.Supported t.1.h t.1.K := by
  simp only [terms,List.mem_append] at ht
  rcases ht with ht | ht
  · by_cases h : iOffset s.b d = 0
    · simp [h] at ht
    · simp only [h,if_false,List.mem_singleton] at ht
      subst t
      exact tail_supported s d ds hs
  · obtain ⟨k,hk,ht⟩ := List.mem_flatMap.mp ht
    have hk' : k ≤ s.K := by
      have hh := List.mem_range.mp hk
      omega
    by_cases hz : k ≠ 0 ∧ s.h k = 0
    · simp [hz] at ht
    · simp only [hz,if_false,List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with ht | ht
      · subst t
        exact shifted_supported s d ds k (k+degree d) hs hk' (Nat.add_le_add_right hk' _)
      · subst t
        exact shifted_supported s d ds k (lower k (degree d)) hs hk'
          ((CP444Support.lower_le_add k (degree d)).trans (Nat.add_le_add_right hk' _))

private theorem flat_sum {α β : Type} (xs : List α) (f : α → List β) (g : β → ℤ) :
    ((xs.flatMap f).map g).sum = (xs.map (fun x => ((f x).map g).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons,List.map_append,List.sum_append,ih]

private theorem range_sum (m : ℕ) (f : ℕ → ℤ) :
    ((List.range m).map f).sum = ∑ k ∈ Finset.range m, f k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ,List.map_append,List.sum_append,Finset.sum_range_succ,ih]
    simp

private theorem eval_sum {ι : Type} (n : ℤ) (s : Finset ι) (f : ι → Polynomial ℤ) :
    Polynomial.eval n (∑ k ∈ s, f k) = ∑ k ∈ s, Polynomial.eval n (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi,Polynomial.eval_add,ih]

/-- Evaluate the raw sparse transition list without using its generated data.
No legality or pruning assumption is needed for this algebraic step. -/
theorem step_terms (n : ℕ) (s : State) (d : Bool) (ds : List Bool)
    (hw : s.word = d::ds) :
    val n s = ((terms s d ds).map (termVal n)).sum := by
  unfold val sem
  rw [hw,CP438Polynomial.read,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C,eval_sum]
  rw [terms,List.map_append,List.sum_append,flat_sum,range_sum]
  congr 1
  · by_cases hz : iOffset s.b d = 0
    · simp [hz]
    · simp [hz,termVal,val,sem,tail]
  · apply Finset.sum_congr rfl
    intro k _
    simp only [Polynomial.eval_mul,Polynomial.eval_add]
    by_cases hk : k = 0
    · subst k
      simp [termVal,val,sem,shifted,CP438Polynomial.count] <;> ring
    · by_cases hz : s.h k = 0
      · simp [hk,hz,CP438Polynomial.count]
      · simp [hk,hz,termVal,val,sem,shifted,CP438Polynomial.count] <;> ring

end CP448Local
#print axioms CP448Local.terms_supported
#print axioms CP448Local.step_terms
