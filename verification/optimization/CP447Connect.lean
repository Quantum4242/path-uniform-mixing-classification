import CP445Meta
import CP445Rank
import CP446Merge

namespace CP447Connect
open CP445State CP443Coeff

noncomputable def value (n : ℕ) (s : State) : ℤ :=
  Polynomial.eval (n : ℤ) (sem s)

noncomputable def termTotal (n : ℕ) : List Term → ℤ
  | [] => 0
  | (s,a,b)::ts => (a+b*(n:ℤ))*value n s + termTotal n ts

theorem total_semRhs (n : ℤ) (f : ℕ → ℤ) (es : List Edge) :
    CP446Merge.total (fun e => e.2.1+e.2.2*n) f es = CP445Rank.semRhs n f es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [CP446Merge.total,CP445Rank.semRhs,ih]

theorem links_sound (n : ℕ) (states : ℕ → State) (i : ℕ) (ts : List Term) (js : List ℕ)
    (hs : ∀ t ∈ ts, CP444Support.Supported t.1.h t.1.K)
    (ht : ∀ j, CP444Support.Supported (states j).h (states j).K)
    (hc : links states i ts js = true) :
    termTotal n ts = CP445Rank.semRhs (n : ℤ) (fun j => value n (states j)) (rawEdges ts js) := by
  induction ts generalizing js with
  | nil =>
    cases js with
    | nil => rfl
    | cons j js => simp [links] at hc
  | cons t ts ih =>
    rcases t with ⟨s,a,b⟩
    cases js with
    | nil => simp [links] at hc
    | cons j js =>
      have hsame : checkSame s (states j) = true := by
        simp only [links, Bool.and_eq_true] at hc
        tauto
      have htail : links states i ts js = true := by
        simp only [links, Bool.and_eq_true] at hc
        tauto
      have he := same_sound s (states j) (hs (s,a,b) (by simp)) (ht j) hsame
      have hv : value n s = value n (states j) := by simp only [value,he]
      simp only [termTotal,rawEdges,CP445Rank.semRhs]
      rw [hv,ih js (fun t h => hs t (by simp [h])) htail]

theorem merged_sound (n : ℤ) (f : ℕ → ℤ) (es fs : List Edge)
    (h : checkMerged es fs = true) :
    CP445Rank.semRhs n f es = CP445Rank.semRhs n f fs := by
  rw [← total_semRhs,← total_semRhs]
  apply CP446Merge.merge_sound
  intro e he
  have hh : sumA es e.1 = sumA fs e.1 ∧ sumB es e.1 = sumB fs e.1 :=
    of_decide_eq_true ((List.all_eq_true.mp h) e he)
  exact hh

theorem meta_all (i : ℕ) (hi : i < 817) :
    checkMeta CP445Meta.rowAt i (CP443Data.rowAt i) = true := by
  let f := fun j => checkMeta CP445Meta.rowAt j (CP443Data.rowAt j)
  change f i = true
  by_cases h0 : i < 32
  · exact CP446Readout.chunk_sound f 0 32 i CP445Meta.checked_chunk0 (by omega) (by omega)
  by_cases h1 : i < 64
  · exact CP446Readout.chunk_sound f 32 32 i CP445Meta.checked_chunk1 (by omega) (by omega)
  by_cases h2 : i < 96
  · exact CP446Readout.chunk_sound f 64 32 i CP445Meta.checked_chunk2 (by omega) (by omega)
  by_cases h3 : i < 128
  · exact CP446Readout.chunk_sound f 96 32 i CP445Meta.checked_chunk3 (by omega) (by omega)
  by_cases h4 : i < 160
  · exact CP446Readout.chunk_sound f 128 32 i CP445Meta.checked_chunk4 (by omega) (by omega)
  by_cases h5 : i < 192
  · exact CP446Readout.chunk_sound f 160 32 i CP445Meta.checked_chunk5 (by omega) (by omega)
  by_cases h6 : i < 224
  · exact CP446Readout.chunk_sound f 192 32 i CP445Meta.checked_chunk6 (by omega) (by omega)
  by_cases h7 : i < 256
  · exact CP446Readout.chunk_sound f 224 32 i CP445Meta.checked_chunk7 (by omega) (by omega)
  by_cases h8 : i < 288
  · exact CP446Readout.chunk_sound f 256 32 i CP445Meta.checked_chunk8 (by omega) (by omega)
  by_cases h9 : i < 320
  · exact CP446Readout.chunk_sound f 288 32 i CP445Meta.checked_chunk9 (by omega) (by omega)
  by_cases h10 : i < 352
  · exact CP446Readout.chunk_sound f 320 32 i CP445Meta.checked_chunk10 (by omega) (by omega)
  by_cases h11 : i < 384
  · exact CP446Readout.chunk_sound f 352 32 i CP445Meta.checked_chunk11 (by omega) (by omega)
  by_cases h12 : i < 416
  · exact CP446Readout.chunk_sound f 384 32 i CP445Meta.checked_chunk12 (by omega) (by omega)
  by_cases h13 : i < 448
  · exact CP446Readout.chunk_sound f 416 32 i CP445Meta.checked_chunk13 (by omega) (by omega)
  by_cases h14 : i < 480
  · exact CP446Readout.chunk_sound f 448 32 i CP445Meta.checked_chunk14 (by omega) (by omega)
  by_cases h15 : i < 512
  · exact CP446Readout.chunk_sound f 480 32 i CP445Meta.checked_chunk15 (by omega) (by omega)
  by_cases h16 : i < 544
  · exact CP446Readout.chunk_sound f 512 32 i CP445Meta.checked_chunk16 (by omega) (by omega)
  by_cases h17 : i < 576
  · exact CP446Readout.chunk_sound f 544 32 i CP445Meta.checked_chunk17 (by omega) (by omega)
  by_cases h18 : i < 608
  · exact CP446Readout.chunk_sound f 576 32 i CP445Meta.checked_chunk18 (by omega) (by omega)
  by_cases h19 : i < 640
  · exact CP446Readout.chunk_sound f 608 32 i CP445Meta.checked_chunk19 (by omega) (by omega)
  by_cases h20 : i < 672
  · exact CP446Readout.chunk_sound f 640 32 i CP445Meta.checked_chunk20 (by omega) (by omega)
  by_cases h21 : i < 704
  · exact CP446Readout.chunk_sound f 672 32 i CP445Meta.checked_chunk21 (by omega) (by omega)
  by_cases h22 : i < 736
  · exact CP446Readout.chunk_sound f 704 32 i CP445Meta.checked_chunk22 (by omega) (by omega)
  by_cases h23 : i < 768
  · exact CP446Readout.chunk_sound f 736 32 i CP445Meta.checked_chunk23 (by omega) (by omega)
  by_cases h24 : i < 800
  · exact CP446Readout.chunk_sound f 768 32 i CP445Meta.checked_chunk24 (by omega) (by omega)
  exact CP446Readout.chunk_sound f 800 17 i CP445Meta.checked_chunk25 (by omega) (by omega)

/-- Final rank readout, conditional only on actual local semantic equations.
The concrete arithmetic and structure chunks are not recomputed. -/
theorem all_values (n : ℕ) (actual : ℕ → ℤ)
    (hs : ∀ i, i < 817 → actual i = (CP443Data.rowAt i).constant +
        CP445Rank.semRhs (n : ℤ) actual (CP443Data.rowAt i).edges) :
    ∀ i, i < 817 → actual i = eval (n : ℤ) (CP443Data.rowAt i).value := by
  apply CP445Rank.sound_prefix (n : ℤ) 817 CP443Data.rowAt actual
  · intro i hi
    exact CP446Readout.arithmetic_all i hi
  · exact hs

end CP447Connect
#print axioms CP447Connect.total_semRhs
#print axioms CP447Connect.links_sound
#print axioms CP447Connect.merged_sound
#print axioms CP447Connect.meta_all
#print axioms CP447Connect.all_values
