import PathUAM.PathZZZZZZZZZZZZZOddSupport
import Mathlib.Data.Nat.Choose.Basic

/-! Occupancy-count estimates at weights six and eight, DP I §4.
With no spare pair there is at most one occupancy vector; with one spare
pair there are at most m choices of the coordinate receiving it. -/
namespace PathUAM.OccupancyBound
open scoped BigOperators
open FastOccupancy

private theorem head_params (d : ℤ) (a b : ℕ)
    (h : d+(a:ℤ)-(b:ℤ)=0) :
    ∃ t : ℕ, a=(-d).toNat+t ∧ b=d.toNat+t ∧ a+b=d.natAbs+2*t := by
  by_cases hd : 0 ≤ d
  · have he := Int.natAbs_of_nonneg hd
    exact ⟨a,by omega,by omega,by omega⟩
  · have he := Int.ofNat_natAbs_of_nonpos (show d ≤ 0 by omega)
    exact ⟨b,by omega,by omega,by omega⟩

private theorem choose_tail_le (p a : ℕ) (ha : a ≤ p) :
    p.choose a * (p-a).factorial ≤ p.factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial ha
  have hp : 1 ≤ a.factorial := Nat.factorial_pos a
  calc
    p.choose a * (p-a).factorial = (p.choose a * (p-a).factorial)*1 := by simp
    _ ≤ (p.choose a * (p-a).factorial)*a.factorial := Nat.mul_le_mul_left _ hp
    _ = p.factorial := by rw [← h]; ring

private theorem weighted_le (p n a b w R : ℕ) (ha : a ≤ p) (hb : b ≤ n)
    (hw : w ≤ (p-a).factorial*(n-b).factorial*R) :
    p.choose a*n.choose b*w ≤ p.factorial*n.factorial*R := by
  calc
    _ ≤ p.choose a*n.choose b*((p-a).factorial*(n-b).factorial*R) :=
      Nat.mul_le_mul_left _ hw
    _ = (p.choose a*(p-a).factorial)*(n.choose b*(n-b).factorial)*R := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (choose_tail_le p a ha) (choose_tail_le n b hb))

private theorem sum_spike_le (s : Finset ℕ) (a C : ℕ) :
    (∑ i ∈ s, if i=a then C else 0) ≤ C := by
  by_cases ha : a ∈ s
  · rw [Finset.sum_eq_single a]
    · simp
    · intro i _ hi; simp [hi]
    · intro hh; exact False.elim (hh ha)
  · have hz : (∑ i ∈ s, if i=a then C else 0) = 0 := by
      apply Finset.sum_eq_zero; intro i hi
      have hn : i ≠ a := fun e => ha (e ▸ hi)
      simp [hn]
    rw [hz]; exact Nat.zero_le _

private theorem pair_spike_le (p n A B C : ℕ) :
    (∑ a ∈ Finset.range (p+1), ∑ b ∈ Finset.range (n+1),
      if a=A then (if b=B then C else 0) else 0) ≤ C := by
  have hrow (a : ℕ) : (∑ b ∈ Finset.range (n+1),
      if a=A then (if b=B then C else 0) else 0) ≤ if a=A then C else 0 := by
    by_cases h : a=A
    · simp only [h,ite_true]; exact sum_spike_le _ _ _
    · simp [h]
  exact (Finset.sum_le_sum (fun a _ => hrow a)).trans (sum_spike_le _ _ _)

/-- For zero or one spare pair the full integer count is bounded by the
product of factorials times the number of possible placements of that pair. -/
theorem ways_bound (l : List ℤ) (p n s : ℕ) (hs : s ≤ 1)
    (hlen : cost l+2*s=p+n) :
    Q25.ways l p n ≤ p.factorial*n.factorial*l.length^s := by
  induction l generalizing p n s with
  | nil =>
    by_cases h : p=0 ∧ n=0
    · rcases h with ⟨rfl,rfl⟩
      have h0 : s=0 := by simp [cost] at hlen <;> omega
      simp [Q25.ways,h0]
    · simp [Q25.ways,h]
  | cons d l ih =>
    let A := (-d).toNat
    let B := d.toNat
    let R := p.factorial*n.factorial*l.length^s
    let C := if s=1 then p.factorial*n.factorial else 0
    have hc : d.natAbs+cost l+2*s=p+n := hlen
    have ht (a b : ℕ) (ha : a ∈ Finset.range (p+1)) (hb : b ∈ Finset.range (n+1)) :
        (if d+(a:ℤ)-(b:ℤ)=0 then p.choose a*n.choose b*Q25.ways l (p-a) (n-b) else 0) ≤
        (if a=A then (if b=B then R else 0) else 0) +
        (if a=A+1 then (if b=B+1 then C else 0) else 0) := by
      by_cases h : d+(a:ℤ)-(b:ℤ)=0
      · rw [if_pos h]
        by_cases hz : Q25.ways l (p-a) (n-b)=0
        · simp [hz]
        have ha' : a ≤ p := by have hh := Finset.mem_range.mp ha; omega
        have hb' : b ≤ n := by have hh := Finset.mem_range.mp hb; omega
        have hv : viable l (p-a) (n-b) := by
          by_contra hn
          exact hz (ways_zero _ _ _ hn)
        have hl := hv.1
        obtain ⟨t,htA,htB,htlen⟩ := head_params d a b h
        have ht' : t ≤ s := by omega
        have htail : cost l + 2*(s-t) = (p-a)+(n-b) := by omega
        have hw := ih (p-a) (n-b) (s-t) (by omega) htail
        have hbound := weighted_le p n a b _ (l.length^(s-t)) ha' hb' hw
        have haA : a=A+t := htA
        have hbB : b=B+t := htB
        by_cases h0 : t=0
        · rw [h0,Nat.sub_zero] at hbound
          have ea : a=A := by omega
          have eb : b=B := by omega
          have ena : a≠A+1 := by omega
          simpa [R,ea,eb,ena] using hbound
        · have h1 : t=1 := by omega
          have h2 : s=1 := by omega
          rw [h1,h2,Nat.sub_self,pow_zero,mul_one] at hbound
          have ea : a=A+1 := by omega
          have eb : b=B+1 := by omega
          have ena : a≠A := by omega
          simpa [C,h2,ea,eb,ena] using hbound
      · simp [h]
    rw [Q25.ways]
    calc
      _ ≤ ∑ a ∈ Finset.range (p+1), ∑ b ∈ Finset.range (n+1),
          ((if a=A then (if b=B then R else 0) else 0) +
            (if a=A+1 then (if b=B+1 then C else 0) else 0)) :=
        Finset.sum_le_sum (fun a ha => Finset.sum_le_sum (fun b hb => ht a b ha hb))
      _ = (∑ a ∈ Finset.range (p+1), ∑ b ∈ Finset.range (n+1),
              if a=A then (if b=B then R else 0) else 0) +
          (∑ a ∈ Finset.range (p+1), ∑ b ∈ Finset.range (n+1),
              if a=A+1 then (if b=B+1 then C else 0) else 0) := by
        simp only [Finset.sum_add_distrib]
      _ ≤ R+C := Nat.add_le_add (pair_spike_le p n A B R) (pair_spike_le p n (A+1) (B+1) C)
      _ = p.factorial*n.factorial*(d::l).length^s := by
        have hh : s=0 ∨ s=1 := by omega
        rcases hh with h|h <;> simp [R,C,h] <;> ring

end PathUAM.OccupancyBound

noncomputable section
open scoped BigOperators
namespace PathUAM.OccupancyBound
open OddMoments LargePrimeGap FreeMoments OddSupport
variable {m : ℕ}

theorem coeff_nonneg (k : ℕ) (v : OddSupport.Vec m) : 0 ≤ freeCoeff m k v := by
  rw [coeff_eq_ways]; positivity

theorem coeff_bound (k s : ℕ) (v : OddSupport.Vec m) (hs : s ≤ 1) (h : weight v+2*s=2*k) :
    freeCoeff m k v ≤ (m:ℝ)⁻¹^k * ((k.factorial:ℝ)^2 * (m:ℝ)^s) := by
  have hh : FastOccupancy.cost (List.ofFn v)+2*s=k+k := by rw [cost_ofFn]; omega
  have hw := ways_bound (List.ofFn v) k k s hs hh
  rw [List.length_ofFn] at hw
  rw [coeff_eq_ways]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hc : (Q25.ways (List.ofFn v) k k:ℝ) ≤ (k.factorial:ℝ)*(k.factorial:ℝ)*(m:ℝ)^s := by exact_mod_cast hw
  simpa [pow_two] using hc

/-- The two coefficient bounds used in the six-type error estimate. -/
theorem trial_bound_six (v : OddSupport.Vec m) (hm : 0 < m) (hv : weight v=6) :
    |freeTrialCoeff m v| ≤ 58464/(m:ℝ)^3 := by
  have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have h3 := coeff_bound 3 0 v (by decide) (by omega)
  have h4 := coeff_bound 4 1 v (by decide) (by omega)
  have b3 : freeCoeff m 3 v ≤ 36/(m:ℝ)^3 := by
    calc
      _ ≤ (m:ℝ)⁻¹^3*((Nat.factorial 3:ℝ)^2*(m:ℝ)^0) := h3
      _ = _ := by norm_num [Nat.factorial]; field_simp [hm0] <;> ring
  have b4 : freeCoeff m 4 v ≤ 576/(m:ℝ)^3 := by
    calc
      _ ≤ (m:ℝ)⁻¹^4*((Nat.factorial 4:ℝ)^2*(m:ℝ)^1) := h4
      _ = _ := by norm_num [Nat.factorial]; field_simp [hm0] <;> ring
  unfold freeTrialCoeff
  rw [coeff_zero_of_weight 0 v (by omega),coeff_zero_of_weight 1 v (by omega),
    coeff_zero_of_weight 2 v (by omega)]
  simp only [mul_zero,sub_zero,zero_add,zero_sub]
  have hh := abs_add_le (-(840:ℝ)*freeCoeff m 3 v) (49*freeCoeff m 4 v)
  rw [abs_mul,abs_mul,abs_of_nonneg (coeff_nonneg 3 v),abs_of_nonneg (coeff_nonneg 4 v)] at hh
  norm_num at hh
  apply hh.trans
  calc
    _ ≤ 840*(36/(m:ℝ)^3)+49*(576/(m:ℝ)^3) := by
      exact add_le_add (mul_le_mul_of_nonneg_left b3 (by norm_num))
        (mul_le_mul_of_nonneg_left b4 (by norm_num))
    _ = _ := by ring

theorem trial_bound_eight (v : OddSupport.Vec m) (hm : 0 < m) (hv : weight v=8) :
    |freeTrialCoeff m v| ≤ 28224/(m:ℝ)^4 := by
  have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have h4 := coeff_bound 4 0 v (by decide) (by omega)
  have b4 : freeCoeff m 4 v ≤ 576/(m:ℝ)^4 := by
    calc
      _ ≤ (m:ℝ)⁻¹^4*((Nat.factorial 4:ℝ)^2*(m:ℝ)^0) := h4
      _ = _ := by norm_num [Nat.factorial]; field_simp [hm0] <;> ring
  unfold freeTrialCoeff
  rw [coeff_zero_of_weight 0 v (by omega),coeff_zero_of_weight 1 v (by omega),
    coeff_zero_of_weight 2 v (by omega),coeff_zero_of_weight 3 v (by omega)]
  simp only [mul_zero,sub_zero,zero_add,abs_mul,abs_of_nonneg (coeff_nonneg 4 v)]
  norm_num
  calc
    _ ≤ 49*(576/(m:ℝ)^4) := mul_le_mul_of_nonneg_left b4 (by norm_num)
    _ = _ := by ring

end PathUAM.OccupancyBound
#print axioms PathUAM.OccupancyBound.ways_bound
#print axioms PathUAM.OccupancyBound.coeff_nonneg
#print axioms PathUAM.OccupancyBound.coeff_bound
#print axioms PathUAM.OccupancyBound.trial_bound_six
#print axioms PathUAM.OccupancyBound.trial_bound_eight
