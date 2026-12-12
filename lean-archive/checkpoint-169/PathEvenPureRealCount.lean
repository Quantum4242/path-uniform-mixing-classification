import PathUAM.PathEvenPureSignatureCount

/-! DP III §4.2. Conversion of integer multiplicities to the real
bounds used in the error envelope. The double-cycle bound uses n≥5;
the original application has n≥35. -/
noncomputable section
namespace PathUAM.EvenPrimePairMass

theorem single_real_bound (N n p : ℕ) (hp : 0<p)
    (h : N≤2*(n/p)) : (N:ℝ)≤2*(n:ℝ)/(p:ℝ) := by
  have hdiv : (n/p)*p≤n := Nat.div_mul_le_self n p
  have hN : (N:ℝ)≤2*((n/p:ℕ):ℝ) := by exact_mod_cast h
  have hd : ((n/p:ℕ):ℝ)*(p:ℝ)≤(n:ℝ) := by exact_mod_cast hdiv
  have hp' : (0:ℝ)<(p:ℝ) := by exact_mod_cast hp
  apply (le_div_iff₀ hp').mpr
  nlinarith only [mul_le_mul_of_nonneg_right hN hp'.le,hd]

theorem double_real_bound (N n : ℕ) (hn : 5≤n)
    (h : N≤4*((n/5).choose 2)) :
    (N:ℝ)≤2*((n:ℝ)/5)*((n:ℝ)/5-1) := by
  let k := n/5
  have hk : 1≤k := by omega
  have hdiv : k*5≤n := Nat.div_mul_le_self n 5
  have hchoose : (k.choose 2)*2≤k*(k-1) := by
    rw [Nat.choose_two_right]
    exact Nat.div_mul_le_self _ _
  have hN : N≤2*(k*(k-1)) := by
    change N≤4*(k.choose 2) at h
    omega
  have hR : (N:ℝ)≤2*(k:ℝ)*((k:ℝ)-1) := by
    have H : (N:ℝ)≤2*(k:ℝ)*((k-1:ℕ):ℝ) := by
      exact_mod_cast (show N≤2*k*(k-1) by simpa [Nat.mul_assoc] using hN)
    rwa [Nat.cast_sub hk,Nat.cast_one] at H
  have hkr : (1:ℝ)≤(k:ℝ) := by exact_mod_cast hk
  have hd : (k:ℝ)*5≤(n:ℝ) := by exact_mod_cast hdiv
  have hle : (k:ℝ)≤(n:ℝ)/5 := by linarith
  calc
    (N:ℝ)≤2*(k:ℝ)*((k:ℝ)-1) := hR
    _≤2*((n:ℝ)/5)*((n:ℝ)/5-1) := by
      apply mul_le_mul
      · linarith
      · linarith
      · linarith
      · positivity

open EvenParity EvenProjective EvenBlockLocalization EvenPrimePartition Localization
variable {m : ℕ}

theorem pure_signature_counts_real (U : Finset (Fin m)) (R : Finset (Fin m → ℤ))
    (h3 : ¬3∣modulus m) (hn : 5≤U.card)
    (hR : ∀ c∈R, (∀ i, c i≠0 → i∈U) ∧ OddMoments.weight c≤10 ∧
      Phase.freq (energy m) c=0 ∧ NoMixed m c ∧ ∃ i, c i≠0) :
    ((R.filter (fun c => OddMoments.weight c=5 ∧ occupied c=5)).card:ℝ)≤2*(U.card:ℝ)/5 ∧
    ((R.filter (fun c => OddMoments.weight c=10 ∧ occupied c=5)).card:ℝ)≤2*(U.card:ℝ)/5 ∧
    ((R.filter (fun c => OddMoments.weight c=7 ∧ occupied c=7)).card:ℝ)≤2*(U.card:ℝ)/7 ∧
    ((R.filter (fun c => OddMoments.weight c=10 ∧ occupied c=10)).card:ℝ)≤
      2*((U.card:ℝ)/5)*((U.card:ℝ)/5-1) := by
  classical
  obtain ⟨h5,h52,h7,h10⟩ := pure_signature_counts U R h3 hR
  exact ⟨single_real_bound _ _ 5 (by decide) h5,
    single_real_bound _ _ 5 (by decide) h52,
    single_real_bound _ _ 7 (by decide) h7,
    double_real_bound _ _ hn h10⟩

end PathUAM.EvenPrimePairMass
#print axioms PathUAM.EvenPrimePairMass.single_real_bound
#print axioms PathUAM.EvenPrimePairMass.double_real_bound
#print axioms PathUAM.EvenPrimePairMass.pure_signature_counts_real
