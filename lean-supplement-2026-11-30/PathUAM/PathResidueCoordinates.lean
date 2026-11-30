import PathUAM.PathRelativeCyclotomic
import Mathlib.Data.Nat.ModEq

namespace PathUAM.ResidueCoordinates
open scoped BigOperators

def index (m n : ℕ) [NeZero m] [NeZero n] (x : Fin m × Fin n) : Fin (m*n) :=
  ⟨(n*x.1.val+m*x.2.val) % (m*n), Nat.mod_lt _ (Nat.mul_pos (NeZero.pos m) (NeZero.pos n))⟩

theorem index_bijective (m n : ℕ) [NeZero m] [NeZero n] (h : m.Coprime n) :
    Function.Bijective (index m n) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by simp⟩
  intro x y he
  have he' : n*x.1.val+m*x.2.val ≡ n*y.1.val+m*y.2.val [MOD m*n] := congrArg Fin.val he
  apply Prod.ext <;> apply Fin.ext
  · have hm := he'.of_dvd (dvd_mul_right m n)
    have h1 : n*x.1.val ≡ n*y.1.val [MOD m] := by
      simpa [Nat.ModEq, Nat.add_mod] using hm
    exact (Nat.ModEq.cancel_left_of_coprime h h1).eq_of_lt_of_lt x.1.isLt y.1.isLt
  · have hn := he'.of_dvd (dvd_mul_left n m)
    have h2 : m*x.2.val ≡ m*y.2.val [MOD n] := by
      simpa [Nat.ModEq, Nat.add_mod] using hn
    exact (Nat.ModEq.cancel_left_of_coprime h.symm h2).eq_of_lt_of_lt x.2.isLt y.2.isLt

theorem evaluation (m n : ℕ) [NeZero m] [NeZero n] (h : m.Coprime n)
    {L : Type*} [Field L] {w : L} (hw : IsPrimitiveRoot w (m*n)) (c : Fin (m*n) → ℤ) :
    (∑ t, (c t : L) * w ^ t.val) =
    ∑ j : Fin n, ∑ i : Fin m, (c (index m n (i,j)) : L) * w ^ (n*i.val+m*j.val) := by
  let E := Equiv.ofBijective _ (index_bijective m n h)
  rw [← E.sum_comp (fun t => (c t : L) * w ^ t.val), Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  change (c (index m n (i,j)) : L) * w ^ ((n*i.val+m*j.val) % (m*n)) = _
  rw [hw.eq_orderOf, pow_mod_orderOf]

/-- Kernel theorem for a single cyclic list, including surjectivity
of the map that reindexes it by the two prime coordinates. -/
theorem cyclic_kernel_iff (p r : ℕ) (hp : p.Prime) (hr : r.Prime)
    [NeZero p] [NeZero r] (h : p.Coprime r) {L : Type*} [Field L] [CharZero L]
    {w : L} (hw : IsPrimitiveRoot w (p*r)) (c : Fin (p*r) → ℤ) :
    (∑ t, (c t : L) * w ^ t.val) = 0 ↔
    ∃ a : Fin p → ℤ, ∃ b : Fin r → ℤ, ∀ i j, c (index p r (i,j)) = a i + b j := by
  rw [evaluation p r h hw]
  exact PathUAM.RelativeCyclotomic.two_prime_kernel_iff p r hp hr h hw _

end PathUAM.ResidueCoordinates
#print axioms PathUAM.ResidueCoordinates.index_bijective
#print axioms PathUAM.ResidueCoordinates.evaluation
#print axioms PathUAM.ResidueCoordinates.cyclic_kernel_iff
