import PathUAM.PathPhaseHaar
import PathUAM.PathZZShortGap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace PathUAM.OddMoments

/-- The even-index path energies in Part I. -/
def energy (m : ℕ) (i : Fin m) : ℝ :=
  2 * Real.cos ((2*Real.pi/(2*m+1)) * (i.val+1))

/-- The real cosine energies agree with the signed-root representation. -/
theorem paired_energy (m : ℕ) (i : Fin m) :
    let n := 2*m+1
    let w := Complex.exp (2*Real.pi*Complex.I / n)
    (energy m i : ℂ) = w^(i.val+1) + w^(n-(i.val+1)) := by
  let n := 2*m+1
  let w := Complex.exp (2*Real.pi*Complex.I / n)
  have hn : n ≠ 0 := by dsimp [n]; omega
  have hw : IsPrimitiveRoot w n := Complex.isPrimitiveRoot_exp n hn
  have hi : i.val+1 ≤ n := by dsimp [n]; have := i.isLt; omega
  have inv : w^(n-(i.val+1)) = (w^(i.val+1))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add, Nat.sub_add_cancel hi, hw.pow_eq_one]
  change (energy m i : ℂ) = w^(i.val+1) + w^(n-(i.val+1))
  rw [inv]
  have hp : w^(i.val+1) = Complex.exp ((((2*Real.pi : ℝ)/n * (i.val+1) : ℝ) : ℂ)*Complex.I) := by
    change Complex.exp _ ^ _ = _
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hp, ← Complex.exp_neg]
  simp only [energy, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
  push_cast
  dsimp only [n]
  push_cast
  ring_nf

def weight {m : ℕ} (c : Fin m → ℤ) : ℕ := ∑ i, (c i).natAbs

theorem real_gap (m : ℕ) (h3 : ¬ 3 ∣ 2*m+1) (c : Fin m → ℤ) (h : weight c ≤ 4)
    (zero : Phase.freq (energy m) c = 0) : c = 0 := by
  let n := 2*m+1
  let w := Complex.exp (2*Real.pi*Complex.I / n)
  have hw : IsPrimitiveRoot w (2*m+1) := Complex.isPrimitiveRoot_exp _ (by omega)
  apply funext
  apply ShortGap.odd_spectral_gap m hw h3 c h
  have hz := congrArg Complex.ofReal zero
  unfold Phase.freq at hz
  push_cast at hz
  simpa only [paired_energy] using hz

/-- On the radius-two integer ball, equality of real Bohr frequencies
is exactly equality of the coefficient vectors. -/
theorem frequency_injective (m : ℕ) (h3 : ¬ 3 ∣ 2*m+1) (c d : Fin m → ℤ)
    (hc : weight c ≤ 2) (hd : weight d ≤ 2) :
    Phase.freq (energy m) c = Phase.freq (energy m) d ↔ c = d := by
  refine ⟨fun he => ?_, fun h => h ▸ rfl⟩
  have bound : weight (c-d) ≤ 4 := by
    have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ => Int.natAbs_sub_le (c i) (d i))
    rw [Finset.sum_add_distrib] at H
    change weight (c-d) ≤ weight c + weight d at H
    omega
  apply sub_eq_zero.mp (real_gap m h3 _ bound ?_)
  simpa [Phase.freq, sub_mul, Finset.sum_sub_distrib] using sub_eq_zero.mpr he

/-- Differences i<j and sums i≤j, with the doubled modes retained. -/
abbrev Target (m : ℕ) :=
  {p : Fin m × Fin m // p.1 < p.2} ⊕ {p : Fin m × Fin m // p.1 ≤ p.2}

def unit {m : ℕ} (i j : Fin m) : ℤ := if j = i then 1 else 0

def code {m : ℕ} : Target m → (Fin m → ℤ)
  | .inl ⟨(i,j),_⟩ => unit i - unit j
  | .inr ⟨(i,j),_⟩ => unit i + unit j

theorem code_weight {m : ℕ} (x : Target m) : weight (code x) ≤ 2 := by
  have one (i : Fin m) : weight (unit i) = 1 := by simp [weight,unit,apply_ite Int.natAbs]
  rcases x with ⟨⟨i,j⟩,h⟩ | ⟨⟨i,j⟩,h⟩
  · have H := Finset.sum_le_sum (s := Finset.univ) (fun k _ => Int.natAbs_sub_le (unit i k) (unit j k))
    rw [Finset.sum_add_distrib] at H
    exact H.trans_eq (by change weight (unit i) + weight (unit j) = 2; rw [one,one])
  · have H := Finset.sum_le_sum (s := Finset.univ) (fun k _ => Int.natAbs_add_le (unit i k) (unit j k))
    rw [Finset.sum_add_distrib] at H
    exact H.trans_eq (by change weight (unit i) + weight (unit j) = 2; rw [one,one])

private theorem code_eq {m : ℕ} (x y : Target m) (h : code x = code y) : x = y := by
  rcases x with ⟨⟨a,b⟩,hab⟩ | ⟨⟨a,b⟩,hab⟩ <;> rcases y with ⟨⟨c,d⟩,hcd⟩ | ⟨⟨c,d⟩,hcd⟩ <;>
    have ha := congrFun h a <;> have hb := congrFun h b <;>
    have hc := congrFun h c <;> have hd := congrFun h d <;>
    simp only [code,unit,Pi.sub_apply,Pi.add_apply] at ha hb hc hd <;> grind

private theorem code_not_neg {m : ℕ} (x y : Target m) : code x ≠ -code y := by
  intro h
  rcases x with ⟨⟨a,b⟩,hab⟩ | ⟨⟨a,b⟩,hab⟩ <;> rcases y with ⟨⟨c,d⟩,hcd⟩ | ⟨⟨c,d⟩,hcd⟩ <;>
    have ha := congrFun h a <;> have hb := congrFun h b <;>
    have hc := congrFun h c <;> have hd := congrFun h d <;>
    simp only [code,unit,Pi.sub_apply,Pi.add_apply,Pi.neg_apply] at ha hb hc hd <;> grind

/-- All Part I target cosines on the actual orbit closure have mean
zero and squared norm 1/2, with off-diagonal inner products zero. -/
theorem target_orthogonality (m : ℕ) (h3 : ¬ 3 ∣ 2*m+1) :
    (∀ x : Target m, (∫ z, Phase.cosine (energy m) (code x) z ∂Phase.law (energy m)) = 0) ∧
    (∀ x y : Target m, (∫ z, Phase.cosine (energy m) (code x) z * Phase.cosine (energy m) (code y) z
      ∂Phase.law (energy m)) = if x=y then (1:ℝ)/2 else 0) := by
  classical
  have f0 : Phase.freq (energy m) 0 = 0 := by simp [Phase.freq]
  constructor
  · intro x
    rw [Phase.haar_cosine, ite_eq_right]
    intro he
    have hz := (frequency_injective m h3 _ 0 (code_weight x) (by simp [weight])).mp (he.trans f0.symm)
    exact code_not_neg x x (by simp [hz])
  · intro x y
    rw [Phase.haar_gram]
    have hneg : weight (-code y) ≤ 2 := by simpa [weight] using code_weight y
    have hsum : Phase.freq (energy m) (code x + code y) ≠ 0 := by
      intro hh
      apply code_not_neg x y
      apply (frequency_injective m h3 _ _ (code_weight x) hneg).mp
      simp only [Phase.freq, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib] at hh
      simp only [Phase.freq, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
      linarith
    have hdiff : Phase.freq (energy m) (code x - code y) = 0 ↔ x=y := by
      simp only [Phase.freq, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
      exact (frequency_injective m h3 _ _ (code_weight x) (code_weight y)).trans
        ⟨code_eq x y, congrArg code⟩
    simp only [hsum, ite_false, zero_add, hdiff]
    split <;> norm_num

#print axioms code_weight
#print axioms target_orthogonality
end PathUAM.OddMoments
#print axioms PathUAM.OddMoments.paired_energy
#print axioms PathUAM.OddMoments.real_gap
#print axioms PathUAM.OddMoments.frequency_injective



