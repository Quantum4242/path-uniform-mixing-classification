import PathUAM.PathZZZZZZZZZZZZZZZZZZZZZZZZZZZZCosetArrayTransport
import PathUAM.PathZZZZZZZZZZZZZZZZZZZCentralMixed

/-! Part I: centered additive arrays have normalized inversion-even axes.
The full cyclic statistics are twice the corresponding spectral statistics.
The remaining global inventory and injection/count bounds are separate. -/
namespace PathUAM.CentralHalfTransport
open scoped BigOperators
open OddCyclicLift Conductor385Closure CosetArrayTransport

local instance (n : ℕ) : NeZero (2*n+1) := ⟨by omega⟩

/-- A symmetric function on an odd cycle decomposes into the origin and
one copy of each of its two equal reflected halves. -/
theorem sum_half {G : Type*} [AddCommMonoid G] (n : ℕ)
    (f : Fin (2*n+1) → G) (h : ∀ i, f (reflect (2*n+1) i) = f i) :
    (∑ i, f i) = f 0 + 2 • (∑ i : Fin n, f (idx n (i,false))) := by
  classical
  let S : Finset (Fin (2*n+1)) := Finset.univ.erase 0
  have hs : S = Finset.univ.image (idx n) := by
    ext j
    constructor
    · intro hj
      have hn : j ≠ 0 := (Finset.mem_erase.mp hj).1
      obtain ⟨x,hx⟩ := idx_surj_nonzero n j (fun hz => hn (Fin.ext hz))
      exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,hx⟩
    · intro hj
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_erase.mpr ⟨fun hz => idx_nonzero n x (congrArg Fin.val hz),Finset.mem_univ _⟩
  have hu : (∑ j ∈ S, f j) + f 0 = ∑ j, f j :=
    Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin (2*n+1)))
  rw [hs,Finset.sum_image (fun _ _ _ _ he => idx_injective n he),Fintype.sum_prod_type] at hu
  have hp (i : Fin n) : f (idx n (i,true)) = f (idx n (i,false)) := by
    simpa [reflect_idx] using h (idx n (i,false))
  simpa only [Fintype.sum_bool,hp,Finset.sum_add_distrib,two_nsmul,add_comm] using hu.symm

/-- Normalization uses the actual zero origin, so the two axes have zero
at their origins and coincide with the row/column values of the array. -/
theorem normalized_axes {p q : ℕ} [NeZero p] [NeZero q]
    (A : Fin p → Fin q → ℤ) (h0 : A 0 0 = 0)
    (hA : ∃ a : Fin p → ℤ, ∃ b : Fin q → ℤ, ∀ i j, A i j = a i + b j) :
    ∀ i j, A i j = A i 0 + A 0 j := by
  obtain ⟨a,b,ha⟩ := hA
  intro i j
  rw [ha i j,ha i 0,ha 0 j]
  rw [ha 0 0] at h0
  omega

/-- Centered scaling commutes with reflection, including the zero point. -/
theorem scaled_reflect (n g d : ℕ) [NeZero n] [NeZero d]
    (hn : n=g*d) (hg : 0<g) (j : Fin d) :
    embed n g d 0 hn hg (reflect d j) = reflect n (embed n g d 0 hn hg j) := by
  apply Fin.ext
  change 0+g*((d-j.val)%d) = (n-(0+g*j.val))%n
  simp only [zero_add]
  by_cases hj : j.val=0
  · simp [hj]
  · have hjlt := j.isLt
    have hlt : g*j.val<n := by
      rw [hn]
      exact Nat.mul_lt_mul_of_pos_left j.isLt hg
    have hp : 0<g*j.val := Nat.mul_pos hg (by omega)
    rw [Nat.mod_eq_of_lt (show d-j.val<d by omega),
        Nat.mod_eq_of_lt (show n-g*j.val<n by omega)]
    calc
      g*(d-j.val) = g*d-g*j.val := Nat.mul_sub _ _ _
      _ = n-g*j.val := congrArg (fun x : ℕ => x-g*j.val) hn.symm

/-- For a symmetric additive array, each axis is symmetric separately. -/
theorem even_axes {r s : ℕ} (A : Fin (2*r+1) → Fin (2*s+1) → ℤ)
    (h : ∀ i j, A (reflect (2*r+1) i) (reflect (2*s+1) j) = A i j) :
    (∀ i, A (reflect (2*r+1) i) 0 = A i 0) ∧
    (∀ j, A 0 (reflect (2*s+1) j) = A 0 j) := by
  have hz (n : ℕ) : reflect (2*n+1) (0 : Fin (2*n+1)) = 0 := by
    apply Fin.ext
    simp [reflect]
  exact ⟨fun i => by simpa only [hz] using h i 0,
         fun j => by simpa only [hz] using h 0 j⟩

/-- On a central CRT row or column, the ambient index is ordinary
scaling. Consequently the actual array has separately even normalized axes. -/
theorem actual_axes (m r s g : ℕ) (c : Fin m → ℤ)
    (hn : 2*m+1=g*((2*r+1)*(2*s+1))) (hg : 0<g) :
    let A := fun i j => lift m c (embed (2*m+1) g ((2*r+1)*(2*s+1)) 0 hn hg
      (ResidueCoordinates.index (2*r+1) (2*s+1) (i,j)))
    A 0 0 = 0 ∧
    (∀ i, A (reflect (2*r+1) i) 0 = A i 0) ∧
    (∀ j, A 0 (reflect (2*s+1) j) = A 0 j) := by
  let A := fun i j => lift m c (embed (2*m+1) g ((2*r+1)*(2*s+1)) 0 hn hg
      (ResidueCoordinates.index (2*r+1) (2*s+1) (i,j)))
  change A 0 0 = 0 ∧ _ ∧ _
  have hl : 2*m+1=(g*(2*s+1))*(2*r+1) := by rw [hn]; ring
  have hr : 2*m+1=(g*(2*r+1))*(2*s+1) := by rw [hn]; ring
  have hgl : 0<g*(2*s+1) := Nat.mul_pos hg (by omega)
  have hgr : 0<g*(2*r+1) := Nat.mul_pos hg (by omega)
  have row (i : Fin (2*r+1)) : A i 0 = lift m c (embed (2*m+1) (g*(2*s+1)) (2*r+1) 0 hl hgl i) := by
    apply congrArg (lift m c)
    apply Fin.ext
    change 0+g*(((2*s+1)*i.val+(2*r+1)*0)%((2*r+1)*(2*s+1))) = 0+(g*(2*s+1))*i.val
    simp only [mul_zero,add_zero,zero_add]
    have hi : (2*s+1)*i.val < (2*r+1)*(2*s+1) := by
      simpa only [mul_comm (2*r+1) (2*s+1)] using
        Nat.mul_lt_mul_of_pos_left i.isLt (show 0<2*s+1 by omega)
    rw [Nat.mod_eq_of_lt hi] <;> ring
  have col (j : Fin (2*s+1)) : A 0 j = lift m c (embed (2*m+1) (g*(2*r+1)) (2*s+1) 0 hr hgr j) := by
    apply congrArg (lift m c)
    apply Fin.ext
    change 0+g*(((2*s+1)*0+(2*r+1)*j.val)%((2*r+1)*(2*s+1))) = 0+(g*(2*r+1))*j.val
    simp only [mul_zero,zero_add]
    have hj : (2*r+1)*j.val < (2*r+1)*(2*s+1) :=
      Nat.mul_lt_mul_of_pos_left j.isLt (show 0<2*r+1 by omega)
    rw [Nat.mod_eq_of_lt hj] <;> ring
  refine ⟨?_,?_,?_⟩
  · rw [row]
    have hz : embed (2*m+1) (g*(2*s+1)) (2*r+1) 0 hl hgl 0 = 0 := by
      apply Fin.ext
      simp [embed]
    rw [hz,lift_zero]
  · intro i
    change A (reflect (2*r+1) i) 0 = A i 0
    rw [row,row,scaled_reflect,lift_even]
  · intro j
    change A 0 (reflect (2*s+1) j) = A 0 j
    rw [col,col,scaled_reflect,lift_even]

/-- All additive coefficient statistics (absolute weight, charge, positive
or negative support, repeated coefficients) admit the same half-axis
formula. No appeal to an enumeration of the ambient modulus is needed. -/
theorem array_statistic {r s : ℕ} (a : Fin (2*r+1) → ℤ) (b : Fin (2*s+1) → ℤ)
    (ha0 : a 0=0) (hb0 : b 0=0)
    (ha : ∀ i, a (reflect (2*r+1) i)=a i)
    (hb : ∀ j, b (reflect (2*s+1) j)=b j)
    (F : ℤ → ℤ) (hF : F 0=0) :
    (∑ i, ∑ j, F (a i+b j)) =
      2*((∑ i : Fin r, F (a (idx r (i,false)))) +
         (∑ j : Fin s, F (b (idx s (j,false)))) +
         2*(∑ i : Fin r, ∑ j : Fin s, F (a (idx r (i,false))+b (idx s (j,false))))) := by
  rw [sum_half r (fun i => ∑ j, F (a i+b j)) (by intro i; simp only [ha])]
  have hrow (i : Fin (2*r+1)) :
      (∑ j, F (a i+b j)) = F (a i) + 2*(∑ j : Fin s, F (a i+b (idx s (j,false)))) := by
    rw [sum_half s (fun j => F (a i+b j)) (by intro j; simp only [hb])]
    simp only [hb0,add_zero,nsmul_eq_mul] <;> norm_num
  have hzero : (∑ j : Fin (2*s+1), F (b j)) =
      2*(∑ j : Fin s, F (b (idx s (j,false)))) := by
    have h := hrow 0
    simpa only [ha0,zero_add,hF] using h
  simp only [hrow,ha0,hF,zero_add,Finset.sum_add_distrib,← Finset.mul_sum,nsmul_eq_mul,hzero]
  ring

/-- The full odd cyclic lift doubles every zero-preserving statistic. -/
theorem spectral_statistic (m : ℕ) (c : Fin m → ℤ) (F : ℤ → ℤ) (hF : F 0=0) :
    (∑ j : Fin (2*m+1), F (lift m c j)) = 2*(∑ i, F (c i)) := by
  rw [sum_half m (fun j => F (lift m c j)) (by intro j; rw [lift_even])]
  simp only [lift_zero,hF,zero_add,lift_idx,nsmul_eq_mul] <;> norm_num

/-- When all nonzero coefficients are in the central coset, the ambient
spectral statistic is exactly the half-array statistic. This applies to
any zero-preserving coefficient statistic, including the counts used in
ClassCosts. -/
theorem central_statistic (m r s g : ℕ) (c : Fin m → ℤ)
    (hn : 2*m+1=g*((2*r+1)*(2*s+1))) (hg : 0<g)
    (hc : (2*r+1).Coprime (2*s+1))
    (hs : ∀ j ∈ support m c, j.val%g=0)
    (a : Fin (2*r+1) → ℤ) (b : Fin (2*s+1) → ℤ)
    (ha0 : a 0=0) (hb0 : b 0=0)
    (ha : ∀ i, a (reflect (2*r+1) i)=a i)
    (hb : ∀ j, b (reflect (2*s+1) j)=b j)
    (hA : ∀ i j, lift m c (embed (2*m+1) g ((2*r+1)*(2*s+1)) 0 hn hg
      (ResidueCoordinates.index (2*r+1) (2*s+1) (i,j))) = a i+b j)
    (F : ℤ → ℤ) (hF : F 0=0) :
    (∑ i, F (c i)) =
      (∑ i : Fin r, F (a (idx r (i,false)))) +
      (∑ j : Fin s, F (b (idx s (j,false)))) +
      2*(∑ i : Fin r, ∑ j : Fin s, F (a (idx r (i,false))+b (idx s (j,false)))) := by
  classical
  have he : (∑ j : Fin (2*m+1), F (lift m c j)) =
      ∑ j : Fin (2*m+1), if j.val%g=0 then F (lift m c j) else 0 := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j.val%g=0
    · simp [hj]
    · have hz : lift m c j=0 := by
        by_contra hh
        exact hj (hs j ((mem_support m c j).mpr hh))
      simp [hj,hz,hF]
  rw [spectral_statistic m c F hF, statistic_coset m c g (2*r+1) (2*s+1) 0 hc hn hg F] at he
  simp only [hA] at he
  rw [array_statistic a b ha0 hb0 ha hb F hF] at he
  omega

#print axioms sum_half
#print axioms normalized_axes
#print axioms scaled_reflect
#print axioms even_axes
#print axioms actual_axes
#print axioms array_statistic
#print axioms spectral_statistic
#print axioms central_statistic
end PathUAM.CentralHalfTransport
