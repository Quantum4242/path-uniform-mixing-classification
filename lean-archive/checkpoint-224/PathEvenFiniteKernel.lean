import PathUAM.PathEvenFinitePrune
import Mathlib.Algebra.Polynomial.Degree.Operations

/-! DP III §6: the finite energy matrices are derived from the actual
primitive-root power basis, not an independently assumed matrix kernel. -/
noncomputable section
open scoped BigOperators
open Polynomial
namespace PathUAM.EvenFinitePrune
open EvenParity EvenGlobalCover

/-- The initial integer powers of a primitive root are independent up
to its cyclotomic degree. -/
theorem primitive_power_independent (N D : ℕ) (hN : 0<N)
    (hD : D≤N.totient) (z : ℂ) (hz : IsPrimitiveRoot z N)
    (v : Fin D → ℤ) (h : (∑ i,(v i:ℂ)*z^i.val)=0) : v=0 := by
  let P : ℚ[X] := ∑ i : Fin D, C (v i:ℚ)*X^i.val
  have he : aeval z P=0 := by
    simpa [P] using h
  have hp : P=0 := by
    by_contra hn
    have hl := CyclotomicKernel.degree_lower N hN hz P hn he
    have hu : P.degree < (D:WithBot ℕ) := degree_sum_fin_lt (fun i : Fin D => (v i:ℚ))
    have hd : (D:WithBot ℕ)≤(N.totient:WithBot ℕ) := by exact_mod_cast hD
    exact (not_lt_of_ge hl) (hu.trans_le hd)
  funext i
  have hc : P.coeff i.val=0 := by rw [hp]; simp
  have hc' : P.coeff i.val=(v i:ℚ) := by
    classical
    unfold P
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have h : i.val≠j.val := fun h => hji (Fin.ext h.symm)
      simp [h]
    · simp
  rw [hc'] at hc
  exact_mod_cast hc

/-- Exact polynomial division identities for the energy columns imply
their equality with the integer power-basis representation. -/
theorem sector_columns_of_division (m : ℕ) (s : Bool) (D : ℕ)
    (M : Fin D → Fin (sectorSize m s) → ℤ)
    (Q : Fin (sectorSize m s) → ℚ[X])
    (hcol : ∀ j,
      X^((sectorEmbedding m s j).val+1)+
      X^(modulus m*2-((sectorEmbedding m s j).val+1)) =
        (∑ i : Fin D,C (M i j:ℚ)*X^i.val)+cyclotomic (modulus m*2) ℚ*Q j) :
    ∀ j,(energy m (sectorEmbedding m s j):ℂ)=
      ∑ i,(M i j:ℂ)*root m^i.val := by
  intro j
  have hz : aeval (root m) (cyclotomic (modulus m*2) ℚ)=0 :=
    (CyclotomicKernel.aeval_zero_iff (modulus m*2) (by unfold modulus; omega)
      (root_primitive m) _).mpr (dvd_refl _)
  have he := congrArg (aeval (root m)) (hcol j)
  rw [root_pair]
  simpa [map_add,map_mul,map_sum,map_pow,aeval_X,aeval_C,hz] using he

theorem sector_matrix_kernel (m : ℕ) (s : Bool) (D : ℕ)
    (hD : D≤(modulus m*2).totient)
    (M : Fin D → Fin (sectorSize m s) → ℤ)
    (Q : Fin (sectorSize m s) → ℚ[X])
    (hcol : ∀ j,
      X^((sectorEmbedding m s j).val+1)+
      X^(modulus m*2-((sectorEmbedding m s j).val+1)) =
        (∑ i : Fin D,C (M i j:ℚ)*X^i.val)+cyclotomic (modulus m*2) ℚ*Q j)
    (c : Fin (sectorSize m s) → ℤ) :
    Phase.freq (fun i => energy m (sectorEmbedding m s i)) c=0 ↔
      ∀ i,(∑ j,M i j*c j)=0 := by
  exact matrix_frequency_iff _ M (root m)
    (sector_columns_of_division m s D M Q hcol)
    (primitive_power_independent (modulus m*2) D
      (by unfold modulus; omega) hD (root m) (root_primitive m)) c

end PathUAM.EvenFinitePrune
#print axioms PathUAM.EvenFinitePrune.primitive_power_independent
#print axioms PathUAM.EvenFinitePrune.sector_columns_of_division
#print axioms PathUAM.EvenFinitePrune.sector_matrix_kernel
