import PathUAM.PathZZZZZSpectrumReadout
import Mathlib.Tactic.IntervalCases

/-! A 20-root support budget for odd moduli whose prime divisors are at
least 11. This is the relation-free branch of the manuscript's Part I.
The proof reuses the previously audited normalization and pair bounds. -/
namespace PathUAM.LargePrimeGap
open scoped BigOperators
open PathUAM.Localization

set_option maxHeartbeats 4000000


theorem minimal_large_card {I L : Type*} [DecidableEq I] [Field L] [CharZero L]
    (n : ℕ) [NeZero n] {w : L} (hw : IsPrimitiveRoot w n)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ n → 11 ≤ p)
    (s : Finset I) (a : I → ℤ) (e : I → ℕ)
    (hbound : ∀ i ∈ s, e i < n)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j)
    (ha : ∀ i ∈ s, a i ≠ 0)
    (hm : MinimalZero (fun i => (a i : L) * w^e i) s)
    (hb : s.card ≤ 20) : s.card = 11 ∨ s.card = 13 ∨ s.card = 17 ∨ s.card = 19 := by
  classical
  let aQ : I → ℚ := fun i => (a i : ℚ)
  have hmQ : MinimalZero (fun i => (aQ i : L) * w^e i) s := by
    simpa only [aQ, Rat.cast_intCast] using hm
  have hnz : ∀ i ∈ s, (aQ i : L) * w^e i ≠ 0 := by
    intro i hi
    rw [show (aQ i : L) = (a i : L) by simp [aQ]]
    exact mul_ne_zero (by simpa using ha i hi) (pow_ne_zero _ (hw.ne_zero (NeZero.ne n)))
  obtain ⟨d,g,r,E,hd,hnd,_,hsq,_,hEb,hEi,hwg,hm',hred⟩ :=
    ReducedConductor.minimal_squarefree_coset n hw s aQ e hmQ hbound hinj hnz
  have hdn : d ∣ n := by rw [hnd]; exact dvd_mul_left d g
  have hdprime : d.Prime := by
    by_contra hnp
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
    have hpdCopy := hpd
    obtain ⟨k,hdk⟩ := hpdCopy
    have hk : k ≠ 1 := by
      intro hk1
      have he : d = p := by simpa [hk1] using hdk
      apply hnp
      rw [he]
      exact hp
    obtain ⟨q,hq,hqk⟩ := Nat.exists_prime_and_dvd hk
    have hqd : q ∣ d := hqk.trans (by rw [hdk]; exact dvd_mul_left k p)
    have hpq : p ≠ q := by
      intro he
      subst q
      obtain ⟨l,hkl⟩ := hqk
      have hpp : p*p ∣ d := by
        refine ⟨l, ?_⟩
        rw [hdk,hkl,mul_assoc]
      exact (Nat.squarefree_iff_prime_squarefree.mp hsq p hp) hpp
    have hp5 := hprime p hp (hpd.trans hdn)
    have hq5 := hprime q hq (hqd.trans hdn)
    have h := CyclicBudget.pair_of_divisors d hsq hwg s aQ E hm' hred p q hp hq hpq hpd hqd
    omega
  have hd5 := hprime d hdprime hdn
  have hmZ : MinimalZero (fun i => (a i : L) * (w^g)^E i) s := by
    simpa only [aQ, Rat.cast_intCast] using hm'
  obtain ⟨c,S,hcard,hout,hmS,hrep⟩ := RelationTransport.cyclic_array d
    (by omega) (w^g) s a E hEb hEi hmZ
  have hz : (∑ t : Fin d, (c t : L) * (w^g)^t.val) = 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by simp [hout i hi])]
    exact hmS.2.1
  have hcst := (IsPrimitiveRoot.sum_eq_zero_iff_forall_eq_int hdprime hwg c).mp hz
  obtain ⟨i,hi⟩ := hm.1
  obtain ⟨x,hx,_,hcx⟩ := hrep i hi
  have hcxnz : c x ≠ 0 := by rw [hcx]; exact ha i hi
  have hS : S = Finset.univ := by
    ext t
    simp only [Finset.mem_univ, iff_true]
    by_contra ht
    exact hcxnz ((hcst x t).trans (hout t ht))
  have hcardd : s.card = d := by
    rw [hS] at hcard
    simpa using hcard.symm
  have hdlo : 11 ≤ d := hd5
  have hdhi : d ≤ 20 := by omega
  interval_cases d <;> norm_num at hdprime <;> omega

private theorem large_decomposition {I G : Type*} [DecidableEq I] [AddCommGroup G]
    (f : I → G) (s : Finset I) (h : Decomposition f s)
    (hb : s.card ≤ 20)
    (hmin : ∀ t : Finset I, t ⊆ s → MinimalZero f t → t.card = 11 ∨ t.card = 13 ∨ t.card = 17 ∨ t.card = 19) :
    s.card = 0 ∨ s.card = 11 ∨ s.card = 13 ∨ s.card = 17 ∨ s.card = 19 := by
  revert hb hmin
  induction h with
  | empty => intro _ _; simp
  | leaf t ht =>
      intro _ hmin
      exact Or.inr (hmin t (fun _ hi => hi) ht)
  | join a b hd ha hb iha ihb =>
      intro hbudget hmin
      have hc := Finset.card_union_of_disjoint hd
      have hca : a.card ≤ 20 := by omega
      have hcb : b.card ≤ 20 := by omega
      have hma : ∀ t : Finset I, t ⊆ a → MinimalZero f t → t.card = 11 ∨ t.card = 13 ∨ t.card = 17 ∨ t.card = 19 := by
        intro t ht hz
        exact hmin t (fun i hi => Finset.mem_union.mpr (Or.inl (ht hi))) hz
      have hmb : ∀ t : Finset I, t ⊆ b → MinimalZero f t → t.card = 11 ∨ t.card = 13 ∨ t.card = 17 ∨ t.card = 19 := by
        intro t ht hz
        exact hmin t (fun i hi => Finset.mem_union.mpr (Or.inr (ht hi))) hz
      have hA := iha hca hma
      have hB := ihb hcb hmb
      omega


theorem even_large_zero_impossible {I L : Type*} [DecidableEq I] [Field L] [CharZero L]
    (n : ℕ) [NeZero n] {w : L} (hw : IsPrimitiveRoot w n)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ n → 11 ≤ p)
    (s : Finset I) (a : I → ℤ) (e : I → ℕ)
    (hbound : ∀ i ∈ s, e i < n)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j)
    (ha : ∀ i ∈ s, a i ≠ 0)
    (hs : s.Nonempty) (heven : s.card % 2 = 0) (hb : s.card ≤ 20) :
    (∑ i ∈ s, (a i : L) * w^e i) ≠ 0 := by
  intro hz
  let f : I → L := fun i => (a i : L) * w^e i
  have hmin : ∀ t : Finset I, t ⊆ s → MinimalZero f t → t.card = 11 ∨ t.card = 13 ∨ t.card = 17 ∨ t.card = 19 := by
    intro t ht hm
    exact minimal_large_card n hw hprime t a e
      (fun i hi => hbound i (ht hi)) (fun i hi j hj => hinj i (ht hi) j (ht hj))
      (fun i hi => ha i (ht hi)) hm (le_trans (Finset.card_le_card ht) hb)
  have hd := decomposition_exists f s hz
  have hc := large_decomposition f s hd hb hmin
  have hp := hs.card_pos
  omega


theorem odd_spectral_gap_ten {L : Type*} [Field L] [CharZero L]
    (m : ℕ) {w : L} (hw : IsPrimitiveRoot w (2*m+1))
    (hprime : ∀ p : ℕ, p.Prime → p ∣ (2*m+1) → 11 ≤ p) (c : Fin m → ℤ)
    (hb : (∑ i, (c i).natAbs) ≤ 10)
    (hz : (∑ i : Fin m, (c i : L) *
      (w^(i.val+1) + w^(2*m+1-(i.val+1)))) = 0) :
    ∀ i, c i = 0 := by
  classical
  let s : Finset (Fin m) := Finset.univ.filter (fun i => c i ≠ 0)
  let t : Finset (Fin m × Bool) := s.product Finset.univ
  let e (x : Fin m × Bool) : ℕ := if x.2 then 2*m+1-(x.1.val+1) else x.1.val+1
  let a (x : Fin m × Bool) : ℤ := c x.1
  letI : NeZero (2*m+1) := ⟨by omega⟩
  have hbound : ∀ x ∈ t, e x < 2*m+1 := by
    rintro ⟨i,b⟩ _
    have hi := i.isLt
    cases b <;> simp [e] <;> omega
  have hinj : ∀ x ∈ t, ∀ y ∈ t, e x = e y → x = y := by
    rintro ⟨i,b⟩ _ ⟨j,d⟩ _ he
    have hi := i.isLt
    have hj := j.isLt
    cases b <;> cases d <;> simp [e] at he ⊢ <;>
      first | exact Fin.ext (by omega) | omega
  have ha : ∀ x ∈ t, a x ≠ 0 := by
    intro x hx
    exact (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).2
  have hsc : s.card ≤ 10 := by
    have hcost : s.card ≤ ∑ i ∈ s, (c i).natAbs := by
      rw [Finset.card_eq_sum_ones]
      apply Finset.sum_le_sum
      intro i hi
      have hn : (c i).natAbs ≠ 0 := by
        simpa using (Finset.mem_filter.mp hi).2
      omega
    have hsum : (∑ i ∈ s, (c i).natAbs) ≤ ∑ i, (c i).natAbs :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ s)
    omega
  have htc : t.card = s.card * 2 := by simp [t, Finset.card_product]
  have hfull : (∑ x : Fin m × Bool, (a x : L) * w^e x) = 0 := by
    rw [Fintype.sum_prod_type]
    simpa [a,e,Fintype.sum_bool,mul_add,add_comm] using hz
  have htz : (∑ x ∈ t, (a x : L) * w^e x) = 0 := by
    rw [Finset.sum_subset (Finset.subset_univ t) (fun x _ hx => by
      have hzero : c x.1 = 0 := by
        by_contra hn
        apply hx
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, Finset.mem_univ _⟩
      simp [a,hzero])]
    exact hfull
  intro i
  by_contra hi
  have hmem : (i,false) ∈ t := Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,Finset.mem_univ _⟩
  exact (even_large_zero_impossible (2*m+1) hw hprime t a e
    hbound hinj ha ⟨(i,false),hmem⟩ (by omega) (by omega)) htz

#print axioms minimal_large_card
#print axioms even_large_zero_impossible
#print axioms odd_spectral_gap_ten
end PathUAM.LargePrimeGap


noncomputable section
open scoped BigOperators
namespace PathUAM.LargePrimeGap
open OddMoments

theorem real_gap_ten (m : ℕ)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ (2*m+1) → 11 ≤ p)
    (c : Fin m → ℤ) (h : weight c ≤ 10)
    (zero : Phase.freq (energy m) c = 0) : c = 0 := by
  let n := 2*m+1
  let w := Complex.exp (2*Real.pi*Complex.I / n)
  have hw : IsPrimitiveRoot w (2*m+1) := Complex.isPrimitiveRoot_exp _ (by omega)
  apply funext
  apply odd_spectral_gap_ten m hw hprime c h
  have hz := congrArg Complex.ofReal zero
  unfold Phase.freq at hz
  push_cast at hz
  simpa only [paired_energy] using hz

private theorem weight_add_le {m : ℕ} (u v : Fin m → ℤ) :
    weight (u+v) ≤ weight u + weight v := by
  have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ => Int.natAbs_add_le (u i) (v i))
  rw [Finset.sum_add_distrib] at H
  exact H

private theorem weight_sub_le {m : ℕ} (u v : Fin m → ℤ) :
    weight (u-v) ≤ weight u + weight v := by
  have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ => Int.natAbs_sub_le (u i) (v i))
  rw [Finset.sum_add_distrib] at H
  exact H

private theorem weight_unit {m : ℕ} (i : Fin m) : weight (unit i) = 1 := by
  simp [weight,unit,apply_ite Int.natAbs]

/-- The independent-lattice recurrence has the same steps as coeff, but
its bottom test is equality to the zero integer vector. -/
def freeCoeff (m : ℕ) : ℕ → (Fin m → ℤ) → ℝ
  | 0, v => if v = 0 then 1 else 0
  | k+1, v => (m:ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, (1/2:ℝ) *
      (freeCoeff m k ((unit i - unit j)+v) + freeCoeff m k ((unit i - unit j)-v))

/-- All Fourier terms reached by the recurrence stay inside the certified
relation-free integer ball. No independence of the actual phase group is assumed. -/
theorem coeff_eq_free (m : ℕ)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ (2*m+1) → 11 ≤ p)
    (k : ℕ) (v : Fin m → ℤ) (hb : weight v + 2*k ≤ 10) :
    coeff m k v = freeCoeff m k v := by
  induction k generalizing v with
  | zero =>
    have hz : Phase.freq (energy m) v = 0 ↔ v = 0 := by
      constructor
      · exact real_gap_ten m hprime v (by omega)
      · intro h; simp [h, Phase.freq]
    simp only [coeff, freeCoeff, hz]
  | succ k ih =>
    simp only [coeff, freeCoeff]
    apply congrArg (fun a : ℝ => (m:ℝ)⁻¹ * a)
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hd : weight (unit i - unit j) ≤ 2 := by
      have h := weight_sub_le (unit i) (unit j)
      rw [weight_unit, weight_unit] at h
      omega
    have ha := weight_add_le (unit i - unit j) v
    have hs := weight_sub_le (unit i - unit j) v
    rw [ih _ (by omega), ih _ (by omega)]

def freeTrialCoeff (m : ℕ) (v : Fin m → ℤ) : ℝ :=
  10000 * freeCoeff m 0 v - 12000 * freeCoeff m 1 v + 5000 * freeCoeff m 2 v -
    840 * freeCoeff m 3 v + 49 * freeCoeff m 4 v

theorem trialCoeff_eq_free (m : ℕ)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ (2*m+1) → 11 ≤ p)
    (v : Fin m → ℤ) (hv : weight v ≤ 2) :
    trialCoeff m v = freeTrialCoeff m v := by
  unfold trialCoeff freeTrialCoeff
  rw [coeff_eq_free m hprime 0 v (by omega),
    coeff_eq_free m hprime 1 v (by omega),
    coeff_eq_free m hprime 2 v (by omega),
    coeff_eq_free m hprime 3 v (by omega),
    coeff_eq_free m hprime 4 v (by omega)]

/-- In this family, a budget involving only the independent-lattice
recurrence suffices for actual path mixing. The budget itself is not
asserted here. -/
theorem uniform_of_free_trial_budget (m : ℕ)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ (2*m+1) → 11 ≤ p)
    (T : ℝ) (hT : 0 < T)
    (gap : 2 * ∑ x, |T * pathTarget m x - freeTrialCoeff m (code x)| <
      T - freeTrialCoeff m 0) : Walk.UniformAverageMixing (2*m) := by
  have h3 : ¬ 3 ∣ 2*m+1 := by
    intro h
    have hh := hprime 3 (by decide) h
    omega
  have hzero : weight (0 : Fin m → ℤ) ≤ 2 := by simp [weight]
  apply OddSpectrum.uniform_of_trial_budget m h3 T hT
  rw [trialCoeff_eq_free m hprime 0 hzero]
  have he (x : Target m) : trialCoeff m (code x) = freeTrialCoeff m (code x) :=
    trialCoeff_eq_free m hprime (code x) (code_weight x)
  simp_rw [he]
  exact gap

end PathUAM.LargePrimeGap
#print axioms PathUAM.LargePrimeGap.real_gap_ten
#print axioms PathUAM.LargePrimeGap.coeff_eq_free
#print axioms PathUAM.LargePrimeGap.trialCoeff_eq_free
#print axioms PathUAM.LargePrimeGap.uniform_of_free_trial_budget
