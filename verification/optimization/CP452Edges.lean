import CP451Restricted

namespace CP452Edges
open CP443Coeff CP445State

def rank (i : ℕ) : ℤ := (CP445Meta.rowAt i).state.r

/-- An edge can raise population by at most one; at the boundary its
affine weight must vanish. This is independent of the arithmetic values. -/
def checkEdge (i : ℕ) (e : Edge) : Bool :=
  decide (rank e.1 ≤ rank i + 1 ∧
    (rank e.1 ≤ rank i ∨ e.2.1 + e.2.2 * rank i = 0))

def check (i : ℕ) : Bool := (CP443Data.rowAt i).edges.all (checkEdge i)

theorem edge_legal (n : ℕ) (i : ℕ) (e : Edge)
    (hc : checkEdge i e = true) (hi : rank i ≤ (n : ℤ))
    (hn : e.2.1 + e.2.2 * (n : ℤ) ≠ 0) : rank e.1 ≤ (n : ℤ) := by
  have h : rank e.1 ≤ rank i + 1 ∧
    (rank e.1 ≤ rank i ∨ e.2.1 + e.2.2 * rank i = 0) := of_decide_eq_true hc
  by_contra hnot
  have heq : (n : ℤ) = rank i := by omega
  rcases h.2 with hle | hz
  · omega
  · exact hn (by rw [heq]; exact hz)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem checked_chunk0 : (List.range 32).all (fun k => check (0+k)) = true := by
  decide +kernel
theorem checked_chunk1 : (List.range 32).all (fun k => check (32+k)) = true := by
  decide +kernel
theorem checked_chunk2 : (List.range 32).all (fun k => check (64+k)) = true := by
  decide +kernel
theorem checked_chunk3 : (List.range 32).all (fun k => check (96+k)) = true := by
  decide +kernel
theorem checked_chunk4 : (List.range 32).all (fun k => check (128+k)) = true := by
  decide +kernel
theorem checked_chunk5 : (List.range 32).all (fun k => check (160+k)) = true := by
  decide +kernel
theorem checked_chunk6 : (List.range 32).all (fun k => check (192+k)) = true := by
  decide +kernel
theorem checked_chunk7 : (List.range 32).all (fun k => check (224+k)) = true := by
  decide +kernel
theorem checked_chunk8 : (List.range 32).all (fun k => check (256+k)) = true := by
  decide +kernel
theorem checked_chunk9 : (List.range 32).all (fun k => check (288+k)) = true := by
  decide +kernel
theorem checked_chunk10 : (List.range 32).all (fun k => check (320+k)) = true := by
  decide +kernel
theorem checked_chunk11 : (List.range 32).all (fun k => check (352+k)) = true := by
  decide +kernel
theorem checked_chunk12 : (List.range 32).all (fun k => check (384+k)) = true := by
  decide +kernel
theorem checked_chunk13 : (List.range 32).all (fun k => check (416+k)) = true := by
  decide +kernel
theorem checked_chunk14 : (List.range 32).all (fun k => check (448+k)) = true := by
  decide +kernel
theorem checked_chunk15 : (List.range 32).all (fun k => check (480+k)) = true := by
  decide +kernel
theorem checked_chunk16 : (List.range 32).all (fun k => check (512+k)) = true := by
  decide +kernel
theorem checked_chunk17 : (List.range 32).all (fun k => check (544+k)) = true := by
  decide +kernel
theorem checked_chunk18 : (List.range 32).all (fun k => check (576+k)) = true := by
  decide +kernel
theorem checked_chunk19 : (List.range 32).all (fun k => check (608+k)) = true := by
  decide +kernel
theorem checked_chunk20 : (List.range 32).all (fun k => check (640+k)) = true := by
  decide +kernel
theorem checked_chunk21 : (List.range 32).all (fun k => check (672+k)) = true := by
  decide +kernel
theorem checked_chunk22 : (List.range 32).all (fun k => check (704+k)) = true := by
  decide +kernel
theorem checked_chunk23 : (List.range 32).all (fun k => check (736+k)) = true := by
  decide +kernel
theorem checked_chunk24 : (List.range 32).all (fun k => check (768+k)) = true := by
  decide +kernel
theorem checked_chunk25 : (List.range 17).all (fun k => check (800+k)) = true := by
  decide +kernel

theorem checked_all (i : ℕ) (hi : i < 817) : check i = true := by
  by_cases h0 : i < 32
  · exact CP446Readout.chunk_sound check 0 32 i checked_chunk0 (by omega) (by omega)
  by_cases h1 : i < 64
  · exact CP446Readout.chunk_sound check 32 32 i checked_chunk1 (by omega) (by omega)
  by_cases h2 : i < 96
  · exact CP446Readout.chunk_sound check 64 32 i checked_chunk2 (by omega) (by omega)
  by_cases h3 : i < 128
  · exact CP446Readout.chunk_sound check 96 32 i checked_chunk3 (by omega) (by omega)
  by_cases h4 : i < 160
  · exact CP446Readout.chunk_sound check 128 32 i checked_chunk4 (by omega) (by omega)
  by_cases h5 : i < 192
  · exact CP446Readout.chunk_sound check 160 32 i checked_chunk5 (by omega) (by omega)
  by_cases h6 : i < 224
  · exact CP446Readout.chunk_sound check 192 32 i checked_chunk6 (by omega) (by omega)
  by_cases h7 : i < 256
  · exact CP446Readout.chunk_sound check 224 32 i checked_chunk7 (by omega) (by omega)
  by_cases h8 : i < 288
  · exact CP446Readout.chunk_sound check 256 32 i checked_chunk8 (by omega) (by omega)
  by_cases h9 : i < 320
  · exact CP446Readout.chunk_sound check 288 32 i checked_chunk9 (by omega) (by omega)
  by_cases h10 : i < 352
  · exact CP446Readout.chunk_sound check 320 32 i checked_chunk10 (by omega) (by omega)
  by_cases h11 : i < 384
  · exact CP446Readout.chunk_sound check 352 32 i checked_chunk11 (by omega) (by omega)
  by_cases h12 : i < 416
  · exact CP446Readout.chunk_sound check 384 32 i checked_chunk12 (by omega) (by omega)
  by_cases h13 : i < 448
  · exact CP446Readout.chunk_sound check 416 32 i checked_chunk13 (by omega) (by omega)
  by_cases h14 : i < 480
  · exact CP446Readout.chunk_sound check 448 32 i checked_chunk14 (by omega) (by omega)
  by_cases h15 : i < 512
  · exact CP446Readout.chunk_sound check 480 32 i checked_chunk15 (by omega) (by omega)
  by_cases h16 : i < 544
  · exact CP446Readout.chunk_sound check 512 32 i checked_chunk16 (by omega) (by omega)
  by_cases h17 : i < 576
  · exact CP446Readout.chunk_sound check 544 32 i checked_chunk17 (by omega) (by omega)
  by_cases h18 : i < 608
  · exact CP446Readout.chunk_sound check 576 32 i checked_chunk18 (by omega) (by omega)
  by_cases h19 : i < 640
  · exact CP446Readout.chunk_sound check 608 32 i checked_chunk19 (by omega) (by omega)
  by_cases h20 : i < 672
  · exact CP446Readout.chunk_sound check 640 32 i checked_chunk20 (by omega) (by omega)
  by_cases h21 : i < 704
  · exact CP446Readout.chunk_sound check 672 32 i checked_chunk21 (by omega) (by omega)
  by_cases h22 : i < 736
  · exact CP446Readout.chunk_sound check 704 32 i checked_chunk22 (by omega) (by omega)
  by_cases h23 : i < 768
  · exact CP446Readout.chunk_sound check 736 32 i checked_chunk23 (by omega) (by omega)
  by_cases h24 : i < 800
  · exact CP446Readout.chunk_sound check 768 32 i checked_chunk24 (by omega) (by omega)
  exact CP446Readout.chunk_sound check 800 17 i checked_chunk25 (by omega) (by omega)

end CP452Edges
#print axioms CP452Edges.checked_chunk0
#print axioms CP452Edges.checked_chunk1
#print axioms CP452Edges.checked_chunk2
#print axioms CP452Edges.checked_chunk3
#print axioms CP452Edges.checked_chunk4
#print axioms CP452Edges.checked_chunk5
#print axioms CP452Edges.checked_chunk6
#print axioms CP452Edges.checked_chunk7
#print axioms CP452Edges.checked_chunk8
#print axioms CP452Edges.checked_chunk9
#print axioms CP452Edges.checked_chunk10
#print axioms CP452Edges.checked_chunk11
#print axioms CP452Edges.checked_chunk12
#print axioms CP452Edges.checked_chunk13
#print axioms CP452Edges.checked_chunk14
#print axioms CP452Edges.checked_chunk15
#print axioms CP452Edges.checked_chunk16
#print axioms CP452Edges.checked_chunk17
#print axioms CP452Edges.checked_chunk18
#print axioms CP452Edges.checked_chunk19
#print axioms CP452Edges.checked_chunk20
#print axioms CP452Edges.checked_chunk21
#print axioms CP452Edges.checked_chunk22
#print axioms CP452Edges.checked_chunk23
#print axioms CP452Edges.checked_chunk24
#print axioms CP452Edges.checked_chunk25
#print axioms CP452Edges.checked_all
#print axioms CP452Edges.edge_legal
