import CP447Connect

namespace CP451Restricted
open CP443Coeff CP445Rank

/-- An illegal child is harmless only when its evaluated edge weight vanishes. -/
theorem congr_nonzero (n : ℤ) (f g : ℕ → ℤ) (es : List Edge)
    (h : ∀ e ∈ es, e.2.1 + e.2.2*n ≠ 0 → f e.1 = g e.1) :
    semRhs n f es = semRhs n g es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem e ha))
    simp only [semRhs, ht]
    by_cases hz : e.2.1 + e.2.2*n = 0
    · simp [hz]
    · rw [h e (by simp) hz]

/-- Restricted rank induction with exactly the nonzero-edge closure obligation.
Arithmetic checker and local soundness are reused, not recomputed. -/
theorem sound_prefix_on (n : ℤ) (m : ℕ) (rows : ℕ → Row)
    (actual : ℕ → ℤ) (legal : ℕ → Prop)
    (hc : ∀ i, i < m → checkRow (fun j => (rows j).value) i (rows i) = true)
    (hs : ∀ i, i < m → legal i →
      actual i = (rows i).constant + semRhs n actual (rows i).edges)
    (hl : ∀ i, i < m → legal i → ∀ e ∈ (rows i).edges,
      e.2.1 + e.2.2*n ≠ 0 → legal e.1) :
    ∀ i, i < m → legal i → actual i = eval n (rows i).value := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi hli
    have hcongr : semRhs n actual (rows i).edges =
        semRhs n (fun j => eval n (rows j).value) (rows i).edges := by
      apply congr_nonzero
      intro e he hn
      have hlt := checked_lower (fun j => (rows j).value) i (rows i) (hc i hi) e he
      exact ih e.1 hlt (hlt.trans hi) (hl i hi hli e he hn)
    calc
      actual i = (rows i).constant + semRhs n actual (rows i).edges := hs i hi hli
      _ = (rows i).constant + evalRhs n (fun j => (rows j).value) (rows i).edges := by
        rw [hcongr, semRhs_eval]
      _ = eval n (rows i).value := (local_sound n _ i (rows i) (hc i hi)).symm

/-- Concrete 817-node arithmetic is already certified. The only remaining
premises are genuine semantic obligations at legal states. -/
theorem dag_on (n : ℤ) (actual : ℕ → ℤ) (legal : ℕ → Prop)
    (hs : ∀ i, i < 817 → legal i →
      actual i = (CP443Data.rowAt i).constant + semRhs n actual (CP443Data.rowAt i).edges)
    (hl : ∀ i, i < 817 → legal i → ∀ e ∈ (CP443Data.rowAt i).edges,
      e.2.1 + e.2.2*n ≠ 0 → legal e.1) :
    ∀ i, i < 817 → legal i → actual i = eval n (CP443Data.rowAt i).value := by
  apply sound_prefix_on n 817 CP443Data.rowAt actual legal
  · intro i hi
    exact CP446Readout.arithmetic_all i hi
  · exact hs
  · exact hl

end CP451Restricted
#print axioms CP451Restricted.congr_nonzero
#print axioms CP451Restricted.sound_prefix_on
#print axioms CP451Restricted.dag_on
