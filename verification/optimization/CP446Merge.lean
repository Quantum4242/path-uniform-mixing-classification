import CP443Data

open scoped BigOperators
namespace CP446Merge
open CP443Coeff

def bucket (w : Edge → ℤ) (es : List Edge) (j : ℕ) : ℤ :=
  match es with
  | [] => 0
  | e::es => (if e.1=j then w e else 0) + bucket w es j

def total (w : Edge → ℤ) (f : ℕ → ℤ) : List Edge → ℤ
  | [] => 0
  | e::es => w e * f e.1 + total w f es

theorem fold_bucket (w : Edge → ℤ) (es : List Edge) (j : ℕ) (a : ℤ) :
    es.foldl (fun a e => a + if e.1=j then w e else 0) a = a + bucket w es j := by
  induction es generalizing a with
  | nil => simp [bucket]
  | cons e es ih =>
    simp only [List.foldl_cons, ih, bucket]
    ring

theorem total_by_bucket (w : Edge → ℤ) (f : ℕ → ℤ) (es : List Edge) (s : Finset ℕ)
    (hs : ∀ e ∈ es, e.1 ∈ s) :
    total w f es = ∑ j ∈ s, bucket w es j * f j := by
  induction es with
  | nil => simp [total,bucket]
  | cons e es ih =>
    have he := hs e (by simp)
    have ht : ∀ t ∈ es, t.1 ∈ s := fun t h => hs t (by simp [h])
    have hsingle : (∑ j ∈ s, (if e.1=j then w e else 0) * f j) = w e * f e.1 := by
      rw [Finset.sum_eq_single e.1]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · intro h
        exact False.elim (h he)
    rw [total, ih ht]
    simp only [bucket, add_mul, Finset.sum_add_distrib]
    rw [hsingle]

theorem bucket_affine (n : ℤ) (es : List Edge) (j : ℕ) :
    bucket (fun e => e.2.1+e.2.2*n) es j =
      bucket (fun e => e.2.1) es j + bucket (fun e => e.2.2) es j * n := by
  induction es with
  | nil => simp [bucket]
  | cons e es ih =>
    by_cases he : e.1=j <;> simp [bucket,he,ih] <;> ring

/-- Merging repeated child indices is valid for arbitrary semantic values.
The checker must establish equality of both affine coefficient buckets. -/
theorem merge_sound (n : ℤ) (f : ℕ → ℤ) (es fs : List Edge)
    (h : ∀ e ∈ es++fs,
      es.foldl (fun a t => a + if t.1=e.1 then t.2.1 else 0) 0 =
        fs.foldl (fun a t => a + if t.1=e.1 then t.2.1 else 0) 0 ∧
      es.foldl (fun a t => a + if t.1=e.1 then t.2.2 else 0) 0 =
        fs.foldl (fun a t => a + if t.1=e.1 then t.2.2 else 0) 0) :
    total (fun e => e.2.1+e.2.2*n) f es =
      total (fun e => e.2.1+e.2.2*n) f fs := by
  let s := ((es++fs).map (fun e => e.1)).toFinset
  have hm (e : Edge) (he : e ∈ es++fs) : e.1 ∈ s := by
    simp only [s,List.mem_toFinset]
    exact List.mem_map.mpr ⟨e,he,rfl⟩
  rw [total_by_bucket _ _ es s (fun e he => hm e (by simp [he])),
      total_by_bucket _ _ fs s (fun e he => hm e (by simp [he]))]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ∈ (es++fs).map (fun e => e.1) := by simpa [s] using hj
  obtain ⟨e,he,hej⟩ := List.mem_map.mp hj'
  have hh := h e he
  simp only [fold_bucket,zero_add] at hh
  rw [← hej, bucket_affine, bucket_affine, hh.1,hh.2]

end CP446Merge

namespace CP446Readout

theorem chunk_sound (f : ℕ → Bool) (base size i : ℕ)
    (h : (List.range size).all (fun j => f (base+j)) = true)
    (hl : base ≤ i) (hu : i < base+size) : f i = true := by
  have hx := (List.all_eq_true.mp h) (i-base) (List.mem_range.mpr (by omega : i-base<size))
  have he : base+(i-base)=i := by omega
  simpa only [he] using hx

theorem arithmetic_all (i : ℕ) (hi : i < 817) :
    CP443Coeff.checkRow CP443Data.values i (CP443Data.rowAt i) = true := by
  let f := fun j => CP443Coeff.checkRow CP443Data.values j (CP443Data.rowAt j)
  change f i = true
  by_cases h0 : i < 32
  · exact chunk_sound f 0 32 i CP443Data.checked_chunk0 (by omega) (by omega)
  by_cases h1 : i < 64
  · exact chunk_sound f 32 32 i CP443Data.checked_chunk1 (by omega) (by omega)
  by_cases h2 : i < 96
  · exact chunk_sound f 64 32 i CP443Data.checked_chunk2 (by omega) (by omega)
  by_cases h3 : i < 128
  · exact chunk_sound f 96 32 i CP443Data.checked_chunk3 (by omega) (by omega)
  by_cases h4 : i < 160
  · exact chunk_sound f 128 32 i CP443Data.checked_chunk4 (by omega) (by omega)
  by_cases h5 : i < 192
  · exact chunk_sound f 160 32 i CP443Data.checked_chunk5 (by omega) (by omega)
  by_cases h6 : i < 224
  · exact chunk_sound f 192 32 i CP443Data.checked_chunk6 (by omega) (by omega)
  by_cases h7 : i < 256
  · exact chunk_sound f 224 32 i CP443Data.checked_chunk7 (by omega) (by omega)
  by_cases h8 : i < 288
  · exact chunk_sound f 256 32 i CP443Data.checked_chunk8 (by omega) (by omega)
  by_cases h9 : i < 320
  · exact chunk_sound f 288 32 i CP443Data.checked_chunk9 (by omega) (by omega)
  by_cases h10 : i < 352
  · exact chunk_sound f 320 32 i CP443Data.checked_chunk10 (by omega) (by omega)
  by_cases h11 : i < 384
  · exact chunk_sound f 352 32 i CP443Data.checked_chunk11 (by omega) (by omega)
  by_cases h12 : i < 416
  · exact chunk_sound f 384 32 i CP443Data.checked_chunk12 (by omega) (by omega)
  by_cases h13 : i < 448
  · exact chunk_sound f 416 32 i CP443Data.checked_chunk13 (by omega) (by omega)
  by_cases h14 : i < 480
  · exact chunk_sound f 448 32 i CP443Data.checked_chunk14 (by omega) (by omega)
  by_cases h15 : i < 512
  · exact chunk_sound f 480 32 i CP443Data.checked_chunk15 (by omega) (by omega)
  by_cases h16 : i < 544
  · exact chunk_sound f 512 32 i CP443Data.checked_chunk16 (by omega) (by omega)
  by_cases h17 : i < 576
  · exact chunk_sound f 544 32 i CP443Data.checked_chunk17 (by omega) (by omega)
  by_cases h18 : i < 608
  · exact chunk_sound f 576 32 i CP443Data.checked_chunk18 (by omega) (by omega)
  by_cases h19 : i < 640
  · exact chunk_sound f 608 32 i CP443Data.checked_chunk19 (by omega) (by omega)
  by_cases h20 : i < 672
  · exact chunk_sound f 640 32 i CP443Data.checked_chunk20 (by omega) (by omega)
  by_cases h21 : i < 704
  · exact chunk_sound f 672 32 i CP443Data.checked_chunk21 (by omega) (by omega)
  by_cases h22 : i < 736
  · exact chunk_sound f 704 32 i CP443Data.checked_chunk22 (by omega) (by omega)
  by_cases h23 : i < 768
  · exact chunk_sound f 736 32 i CP443Data.checked_chunk23 (by omega) (by omega)
  by_cases h24 : i < 800
  · exact chunk_sound f 768 32 i CP443Data.checked_chunk24 (by omega) (by omega)
  exact chunk_sound f 800 17 i CP443Data.checked_chunk25 (by omega) (by omega)

end CP446Readout
#print axioms CP446Merge.fold_bucket
#print axioms CP446Merge.total_by_bucket
#print axioms CP446Merge.bucket_affine
#print axioms CP446Merge.merge_sound
#print axioms CP446Readout.chunk_sound
#print axioms CP446Readout.arithmetic_all
