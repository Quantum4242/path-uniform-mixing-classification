import PathUAM.PathEvenReadCertificate

namespace PathUAM.EvenReadCertificate

/-- Reassemble an original 128-row block from sixteen independently
checked subblocks of width eight. The tail remains clipped by array size. -/
theorem join128 (rows : Array Row) (start : ℕ)
    (h : ∀ k : ℕ, k<16 → checkBlock rows (start+k*8) 8=true) :
    checkBlock rows start 128=true := by
  unfold checkBlock
  apply List.all_eq_true.mpr
  intro j hj
  have hj' := List.mem_range.mp hj
  have h128 : j<128 := lt_of_lt_of_le hj' (min_le_left _ _)
  have hsize : j<rows.size-start := lt_of_lt_of_le hj' (min_le_right _ _)
  let k := j/8
  let t := j%8
  have hk : k<16 := by dsimp [k]; omega
  have ht : t<8 := Nat.mod_lt j (by decide)
  have he : k*8+t=j := by dsimp [k,t]; omega
  have ht' : t<min 8 (rows.size-(start+k*8)) := by omega
  have H := checkBlock_at rows (start+k*8) 8 t (h k hk) ht'
  rw [show start+k*8+t=start+j by omega] at H
  exact H

end PathUAM.EvenReadCertificate
#print axioms PathUAM.EvenReadCertificate.join128
