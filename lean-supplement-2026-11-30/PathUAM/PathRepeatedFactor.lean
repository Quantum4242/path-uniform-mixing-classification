import PathUAM.PathLocalization
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

namespace PathUAM.RepeatedFactor
open IsCyclotomicExtension Polynomial
open scoped BigOperators

/-- If d divides n, the first d powers of a primitive (dn)-th root are
independent over the rational n-th cyclotomic field. This isolates each
residue class before passing to the squarefree conductor. -/
theorem independent (d n : ℕ) [NeZero d] [NeZero n] (h : d ∣ n)
    (K L : Type*) [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L]
    [IsCyclotomicExtension {n} ℚ K] {w : L} (hw : IsPrimitiveRoot w (d*n)) :
    LinearIndependent K (fun i : Fin d => w ^ i.val) := by
  let S := IntermediateField.adjoin K ({w} : Set L)
  have hi : IsIntegral K w := (hw.isIntegral (Nat.mul_pos (NeZero.pos d) (NeZero.pos n))).tower_top
  let := IntermediateField.adjoin.finiteDimensional hi
  let := IsCyclotomicExtension.finiteDimensional {n} ℚ K
  let : FiniteDimensional ℚ S := Module.Finite.trans K S
  let v : S := ⟨w, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩
  have hv : IsPrimitiveRoot v (d*n) := IsPrimitiveRoot.of_map_of_injective
    (f := algebraMap S L) (ζ := v) hw (algebraMap S L).injective
  have lb := hv.lcm_totient_le_finrank (K := ℚ) hv (cyclotomic.irreducible_rat
    (Nat.lcm_pos (Nat.mul_pos (NeZero.pos d) (NeZero.pos n)) (Nat.mul_pos (NeZero.pos d) (NeZero.pos n))))
  rw [Nat.lcm_self, Nat.totient_mul_of_dvd h, mul_comm d, ← Module.finrank_mul_finrank ℚ K S,
    IsCyclotomicExtension.finrank K (cyclotomic.irreducible_rat (NeZero.pos n))] at lb
  have hd : d ≤ (minpoly K w).natDegree := by
    rw [← IntermediateField.adjoin.finrank hi]
    exact Nat.le_of_mul_le_mul_left lb (Nat.totient_pos.mpr (NeZero.pos n))
  exact (linearIndependent_pow (K := K) w).comp (Fin.castLE hd) (Fin.castLE_injective hd)

/-- Each residue class modulo d in a zero relation has zero evaluation.
All coefficients are retained, including signs. -/
theorem residue_sums_zero (d n : ℕ) [NeZero d] [NeZero n] (h : d ∣ n)
    {L : Type*} [Field L] [CharZero L] {w : L} (hw : IsPrimitiveRoot w (d*n))
    (A : Fin d → Fin n → ℤ)
    (hz : (∑ i, ∑ j, (A i j : L) * w ^ (d*j.val+i.val)) = 0) :
    ∀ i, (∑ j, (A i j : L) * (w^d)^j.val) = 0 := by
  let K := IntermediateField.adjoin ℚ ({w^d} : Set L)
  have hx : IsPrimitiveRoot (w^d) n := IsPrimitiveRoot.pow (Nat.mul_pos (NeZero.pos d) (NeZero.pos n)) hw rfl
  let := hx.intermediateField_adjoin_isCyclotomicExtension ℚ
  let u : K := ⟨w^d, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩
  let c (i : Fin d) : K := ∑ j, (A i j : K) * u ^ j.val
  have hc (i) : algebraMap K L (c i) = ∑ j, (A i j : L) * (w^d)^j.val := by simp [c,u]
  have hz' : (∑ i, c i • w ^ i.val) = 0 := by
    simpa only [Algebra.smul_def, hc, Finset.sum_mul, mul_assoc, pow_add, pow_mul] using hz
  intro i
  rw [← hc, (Fintype.linearIndependent_iff.mp (independent d n h K L hw) c hz' i), map_zero]

/-- A minimal rational relation at order dn cannot cross two residue
classes modulo d when d divides n. Indices retain the given coefficients. -/
theorem minimal_one_residue {I L : Type*} [DecidableEq I] [Field L] [CharZero L]
    (d n : ℕ) [NeZero d] [NeZero n] (hd : d ∣ n) {w : L}
    (hw : IsPrimitiveRoot w (d*n)) (s : Finset I) (a : I → ℚ) (e : I → ℕ)
    (hm : PathUAM.Localization.MinimalZero (fun i => (a i : L) * w ^ e i) s) :
    ∃ r : Fin d, ∀ i ∈ s, e i % d = r.val := by
  classical
  let K := IntermediateField.adjoin ℚ ({w^d} : Set L)
  have hx : IsPrimitiveRoot (w^d) n := IsPrimitiveRoot.pow (Nat.mul_pos (NeZero.pos d) (NeZero.pos n)) hw rfl
  let := hx.intermediateField_adjoin_isCyclotomicExtension ℚ
  let u : K := ⟨w^d, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩
  let r (i : I) : Fin d := ⟨e i % d, Nat.mod_lt _ (NeZero.pos d)⟩
  let fiber (k : Fin d) := s.filter (fun i => r i = k)
  let c (k : Fin d) : K := ∑ i ∈ fiber k, (a i : K) * u ^ (e i / d)
  have piece (k : Fin d) : c k • w ^ k.val = ∑ i ∈ fiber k, (a i : L) * w ^ e i := by
    simp only [c, Algebra.smul_def, map_sum, map_mul, map_ratCast, map_pow, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have hr := congrArg Fin.val (Finset.mem_filter.mp hi).2
    change e i % d = k.val at hr
    change ((a i : L) * (w^d)^(e i/d)) * w^k.val = _
    rw [mul_assoc, ← pow_mul, ← pow_add, ← hr, Nat.div_add_mod]
  have hz : (∑ k, c k • w ^ k.val) = 0 := by
    simp_rw [piece]
    change (∑ k, ∑ i ∈ s.filter (fun i => r i = k), _) = 0
    rw [Finset.sum_fiberwise_of_maps_to (fun i (_ : i ∈ s) => Finset.mem_univ (r i))]
    exact hm.2.1
  obtain ⟨i, hi⟩ := hm.1
  refine ⟨r i, ?_⟩
  have he : fiber (r i) = s := by
    by_contra hne
    have hsub : fiber (r i) ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset .., hne⟩
    have hn : (fiber (r i)).Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
    apply hm.2.2 _ hsub hn
    rw [← piece, Fintype.linearIndependent_iff.mp (independent d n hd K L hw) c hz, zero_smul]
  intro j hj
  have hj' : j ∈ fiber (r i) := he.symm ▸ hj
  exact congrArg Fin.val (Finset.mem_filter.mp hj').2

/-- Reduced order in exponent coordinates: at each prime divisor of N the
support occupies more than one residue class, i.e. lies in no coset of an
index-prime subgroup. This is the squarefree part of the localization. -/
theorem reduced_squarefree {I L : Type*} [DecidableEq I] [Field L] [CharZero L]
    (N : ℕ) [NeZero N] {w : L} (hw : IsPrimitiveRoot w N)
    (s : Finset I) (a : I → ℚ) (e : I → ℕ)
    (hm : PathUAM.Localization.MinimalZero (fun i => (a i : L) * w ^ e i) s)
    (reduced : ∀ p : ℕ, p.Prime → p ∣ N → ∃ i ∈ s, ∃ j ∈ s, e i % p ≠ e j % p) :
    Squarefree N := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hsq
  obtain ⟨k,hk⟩ := hsq
  rw [Nat.mul_assoc] at hk
  have hn : N ≠ 0 := NeZero.ne _
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p*k) := ⟨fun hz => hn (by simp [hk,hz])⟩
  obtain ⟨r,hr⟩ := minimal_one_residue p (p*k) (dvd_mul_right p k) (hk ▸ hw) s a e hm
  obtain ⟨i,hi,j,hj,hij⟩ := reduced p hp ⟨_,hk⟩
  exact hij ((hr i hi).trans (hr j hj).symm)

#print axioms minimal_one_residue
#print axioms reduced_squarefree
end PathUAM.RepeatedFactor
#print axioms PathUAM.RepeatedFactor.independent
#print axioms PathUAM.RepeatedFactor.residue_sums_zero

