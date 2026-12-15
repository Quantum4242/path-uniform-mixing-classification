import CP443Data

namespace CP445Rank

open CP443Coeff

def semRhs (n : ℤ) (actual : ℕ → ℤ) : List Edge → ℤ
  | [] => 0
  | e::es => (e.2.1+e.2.2*n)*actual e.1 + semRhs n actual es

theorem semRhs_eval (n : ℤ) (values : ℕ → List ℤ) (es : List Edge) :
    semRhs n (fun j => eval n (values j)) es = evalRhs n values es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [semRhs,evalRhs,ih]

theorem semRhs_congr (n : ℤ) (f g : ℕ → ℤ) (es : List Edge)
    (h : ∀ e ∈ es, f e.1 = g e.1) : semRhs n f es = semRhs n g es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [semRhs]
    rw [h e (by simp), ih (fun e he => h e (by simp [he]))]

theorem checked_lower (values : ℕ → List ℤ) (i : ℕ) (row : Row)
    (hc : checkRow values i row=true) (e : Edge) (he : e ∈ row.edges) : e.1 < i := by
  have h : row.edges.all (fun e => decide (e.1 < i))=true := by
    simp only [checkRow, Bool.and_eq_true] at hc
    exact hc.1
  exact of_decide_eq_true ((List.all_eq_true.mp h) e he)

/-- Consume certified local arithmetic and a separate semantic recurrence.
No evaluation of the concrete arithmetic certificate is repeated. -/
theorem sound_prefix (n : ℤ) (m : ℕ) (rows : ℕ → Row) (actual : ℕ → ℤ)
    (hc : ∀ i, i < m → checkRow (fun j => (rows j).value) i (rows i)=true)
    (hs : ∀ i, i < m → actual i = (rows i).constant + semRhs n actual (rows i).edges) :
    ∀ i, i < m → actual i = eval n (rows i).value := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have hcongr : semRhs n actual (rows i).edges =
        semRhs n (fun j => eval n (rows j).value) (rows i).edges := by
      apply semRhs_congr
      intro e he
      have he' := checked_lower (fun j => (rows j).value) i (rows i) (hc i hi) e he
      exact ih e.1 he' (he'.trans hi)
    calc
      actual i = (rows i).constant + semRhs n actual (rows i).edges := hs i hi
      _ = (rows i).constant + evalRhs n (fun j => (rows j).value) (rows i).edges := by
        rw [hcongr,semRhs_eval]
      _ = eval n (rows i).value := (local_sound n _ i (rows i) (hc i hi)).symm

end CP445Rank
#print axioms CP445Rank.semRhs_eval
#print axioms CP445Rank.semRhs_congr
#print axioms CP445Rank.checked_lower
#print axioms CP445Rank.sound_prefix
