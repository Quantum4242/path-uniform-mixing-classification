import CP447Connect

namespace CP453Support
open CP445State

def supportedAt (i : ℕ) : Prop :=
  CP444Support.Supported (CP445Meta.rowAt i).state.h (CP445Meta.rowAt i).state.K

set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem chunk0 (i : ℕ) (hl : 0 ≤ i) (hu : i < 32) : supportedAt i := by
  interval_cases i <;> exact bins_supported _ _ _ _ _
theorem chunk1 (i : ℕ) (hl : 32 ≤ i) (hu : i < 64) : supportedAt i := by
  interval_cases i <;> exact bins_supported _ _ _ _ _
theorem chunk2 (i : ℕ) (hl : 64 ≤ i) (hu : i < 96) : supportedAt i := by
  interval_cases i <;> exact bins_supported _ _ _ _ _
theorem chunk3 (i : ℕ) (hl : 96 ≤ i) (hu : i < 128) : supportedAt i := by
  interval_cases i <;> exact bins_supported _ _ _ _ _
theorem chunk4 (i : ℕ) (hl : 128 ≤ i) (hu : i < 160) : supportedAt i := by
  interval_cases i <;> exact bins_supported _ _ _ _ _
theorem chunk5 (i : ℕ) (hl : 160 ≤ i) (hu : i < 192) : supportedAt i := by
  interval_cases i <;> exact bins_supported _ _ _ _ _
theorem chunk6 (i : ℕ) (hl : 192 ≤ i) (hu : i < 224) : supportedAt i := by
  interval_cases i <;> exact bins_supported _ _ _ _ _
theorem chunk7 (i : ℕ) (hl : 224 ≤ i) (hu : i < 256) : supportedAt i := by
  interval_cases i <;> exact bins_supported _ _ _ _ _
theorem chunk8 (i : ℕ) (hl : 256 ≤ i) (hu : i < 288) : supportedAt i := by
  interval_cases i <;> exact bins_supported _ _ _ _ _
theorem chunk9 (i : ℕ) (hl : 288 ≤ i) (hu : i < 320) : supportedAt i := by
  interval_cases i <;> exact bins_supported _ _ _ _ _
theorem chunk10 (i : ℕ) (hl : 320 ≤ i) (hu : i < 352) : supportedAt i := by
  interval_cases i <;> exact bins_supported _ _ _ _ _
theorem chunk11 (i : ℕ) (hl : 352 ≤ i) (hu : i < 384) : supportedAt i := by
  interval_cases i <;> exact bins_supported _ _ _ _ _
theorem chunk12 (i : ℕ) (hl : 384 ≤ i) (hu : i < 416) : supportedAt i := by
  interval_cases i <;> exact bins_supported _ _ _ _ _
theorem chunk13 (i : ℕ) (hl : 416 ≤ i) (hu : i < 448) : supportedAt i := by
  interval_cases i <;> exact bins_supported _ _ _ _ _
theorem chunk14 (i : ℕ) (hl : 448 ≤ i) (hu : i < 480) : supportedAt i := by
  interval_cases i <;> exact bins_supported _ _ _ _ _
theorem chunk15 (i : ℕ) (hl : 480 ≤ i) (hu : i < 512) : supportedAt i := by
  interval_cases i <;> exact bins_supported _ _ _ _ _
theorem chunk16 (i : ℕ) (hl : 512 ≤ i) (hu : i < 544) : supportedAt i := by
  interval_cases i <;> exact bins_supported _ _ _ _ _
theorem chunk17 (i : ℕ) (hl : 544 ≤ i) (hu : i < 576) : supportedAt i := by
  interval_cases i <;> exact bins_supported _ _ _ _ _
theorem chunk18 (i : ℕ) (hl : 576 ≤ i) (hu : i < 608) : supportedAt i := by
  interval_cases i <;> exact bins_supported _ _ _ _ _
theorem chunk19 (i : ℕ) (hl : 608 ≤ i) (hu : i < 640) : supportedAt i := by
  interval_cases i <;> exact bins_supported _ _ _ _ _
theorem chunk20 (i : ℕ) (hl : 640 ≤ i) (hu : i < 672) : supportedAt i := by
  interval_cases i <;> exact bins_supported _ _ _ _ _
theorem chunk21 (i : ℕ) (hl : 672 ≤ i) (hu : i < 704) : supportedAt i := by
  interval_cases i <;> exact bins_supported _ _ _ _ _
theorem chunk22 (i : ℕ) (hl : 704 ≤ i) (hu : i < 736) : supportedAt i := by
  interval_cases i <;> exact bins_supported _ _ _ _ _
theorem chunk23 (i : ℕ) (hl : 736 ≤ i) (hu : i < 768) : supportedAt i := by
  interval_cases i <;> exact bins_supported _ _ _ _ _
theorem chunk24 (i : ℕ) (hl : 768 ≤ i) (hu : i < 800) : supportedAt i := by
  interval_cases i <;> exact bins_supported _ _ _ _ _
theorem chunk25 (i : ℕ) (hl : 800 ≤ i) (hu : i < 817) : supportedAt i := by
  interval_cases i <;> exact bins_supported _ _ _ _ _
theorem all_supported (i : ℕ) : supportedAt i := by
  by_cases hi : i < 817
  · by_cases h0 : i < 32
    · exact chunk0 i (by omega) h0
    by_cases h1 : i < 64
    · exact chunk1 i (by omega) h1
    by_cases h2 : i < 96
    · exact chunk2 i (by omega) h2
    by_cases h3 : i < 128
    · exact chunk3 i (by omega) h3
    by_cases h4 : i < 160
    · exact chunk4 i (by omega) h4
    by_cases h5 : i < 192
    · exact chunk5 i (by omega) h5
    by_cases h6 : i < 224
    · exact chunk6 i (by omega) h6
    by_cases h7 : i < 256
    · exact chunk7 i (by omega) h7
    by_cases h8 : i < 288
    · exact chunk8 i (by omega) h8
    by_cases h9 : i < 320
    · exact chunk9 i (by omega) h9
    by_cases h10 : i < 352
    · exact chunk10 i (by omega) h10
    by_cases h11 : i < 384
    · exact chunk11 i (by omega) h11
    by_cases h12 : i < 416
    · exact chunk12 i (by omega) h12
    by_cases h13 : i < 448
    · exact chunk13 i (by omega) h13
    by_cases h14 : i < 480
    · exact chunk14 i (by omega) h14
    by_cases h15 : i < 512
    · exact chunk15 i (by omega) h15
    by_cases h16 : i < 544
    · exact chunk16 i (by omega) h16
    by_cases h17 : i < 576
    · exact chunk17 i (by omega) h17
    by_cases h18 : i < 608
    · exact chunk18 i (by omega) h18
    by_cases h19 : i < 640
    · exact chunk19 i (by omega) h19
    by_cases h20 : i < 672
    · exact chunk20 i (by omega) h20
    by_cases h21 : i < 704
    · exact chunk21 i (by omega) h21
    by_cases h22 : i < 736
    · exact chunk22 i (by omega) h22
    by_cases h23 : i < 768
    · exact chunk23 i (by omega) h23
    by_cases h24 : i < 800
    · exact chunk24 i (by omega) h24
    exact chunk25 i (by omega) hi
  · have hsize : CP445Meta.rows.size = 817 := by decide +kernel
    have hn : ¬ i < CP445Meta.rows.size := by rw [hsize]; exact hi
    unfold supportedAt CP445Meta.rowAt
    have hnone : CP445Meta.rows[i]? = none := by
      first
      | exact getElem?_neg hn
      | exact getElem?_neg _ hn
      | simp [Array.getElem?_def, hn]
    rw [hnone]
    exact bins_supported false [] 0 0 []

end CP453Support
#print axioms CP453Support.chunk0
#print axioms CP453Support.chunk1
#print axioms CP453Support.chunk2
#print axioms CP453Support.chunk3
#print axioms CP453Support.chunk4
#print axioms CP453Support.chunk5
#print axioms CP453Support.chunk6
#print axioms CP453Support.chunk7
#print axioms CP453Support.chunk8
#print axioms CP453Support.chunk9
#print axioms CP453Support.chunk10
#print axioms CP453Support.chunk11
#print axioms CP453Support.chunk12
#print axioms CP453Support.chunk13
#print axioms CP453Support.chunk14
#print axioms CP453Support.chunk15
#print axioms CP453Support.chunk16
#print axioms CP453Support.chunk17
#print axioms CP453Support.chunk18
#print axioms CP453Support.chunk19
#print axioms CP453Support.chunk20
#print axioms CP453Support.chunk21
#print axioms CP453Support.chunk22
#print axioms CP453Support.chunk23
#print axioms CP453Support.chunk24
#print axioms CP453Support.chunk25
#print axioms CP453Support.all_supported
