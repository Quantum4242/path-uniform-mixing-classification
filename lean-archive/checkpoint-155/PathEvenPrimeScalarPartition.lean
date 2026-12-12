import PathUAM.PathEvenPrimeCanonical

noncomputable section
open scoped BigOperators
namespace PathUAM.EvenPrimePairMass
open EvenParity EvenProjective EvenBlockLocalization EvenPrimePartition Localization
variable {m : ℕ}

/-- Retain the original minimal-zero evidence when compressing the pure
prime partition. The previous paired_partition only returned support and
absolute magnitudes, which are insufficient to invoke block_sign_scalar. -/
theorem paired_partition_minimal (c : Fin m → ℤ)
    (h3 : ¬3∣modulus m) (hb : OddMoments.weight c≤10)
    (hz : Phase.freq (energy m) c=0) (hpure : NoMixed m c) :
    ∃ B : Finset (Finset (Fin (modulus m))), B.card≤4 ∧
      (∀ C∈B, C⊆support m c ∧ PrimeBlock m c C ∧ MinimalZero (term m c) C) ∧
      (∀ i∈support m c, ∃ C∈B, i∈C) ∧
      (∀ C∈B, ∀ D∈B, C≠D → Disjoint C D) ∧
      (∀ C∈B, C.image (mirror m)∈B ∧ C.image (mirror m)≠C) := by
  classical
  obtain ⟨B,hB,hcover,hdisj,hsum⟩ := PrimePartition.partition_exists (term m c)
    (support m c) ((lift_relation_iff m c).mpr hz)
  have hp (C : Finset (Fin (modulus m))) (hC : C∈B) : PrimeBlock m c C :=
    actual_prime m c h3 hpure C (hB C hC).1 (hB C hC).2
  have hf : ∀ C∈B, 5≤C.card := by
    intro C hC
    obtain ⟨p,g,r,A,_,h5,_,_,_,_,hc,_,_⟩ := hp C hC
    omega
  have H : (∑ C∈B, (5:ℕ))≤∑ C∈B,C.card := Finset.sum_le_sum hf
  rw [hsum] at H
  have H' : 5*B.card≤(support m c).card := by
    simpa [Finset.sum_const,nsmul_eq_mul,Nat.mul_comm] using H
  have hs := support_card_le m c
  have hcard : B.card≤4 := by omega
  have hp' : ∀ C∈B, C⊆support m c ∧ PrimeBlock m c C :=
    fun C hC => ⟨(hB C hC).1,hp C hC⟩
  exact ⟨B,hcard,fun C hC => ⟨(hB C hC).1,hp C hC,(hB C hC).2⟩,
    hcover,hdisj,fun C hC => reflected_partner m c B hcard hp' hcover C hC⟩

/-- A prime block with its genuine vanishing proof has a single signed
normalized scalar; the geometric witnesses are kept for reconstruction. -/
def ScalarPrimeBlock (c : Fin m → ℤ) (C : Finset (Fin (modulus m))) : Prop :=
  ∃ (p g r A : ℕ) (hn : modulus m=g*p) (hr : r<g),
    p.Prime ∧ 5≤p ∧ p%2=1 ∧ 0<A ∧ C.card=p ∧
    C=residue (modulus m) g r ∧
    (∀ i∈C,(lift m c i).natAbs=A) ∧
    (∃ K : ℤ, ∀ i : Fin p, EvenCosetTransport.coeff m c g p r hn hr i=K)

theorem scalar_of_minimal (c : Fin m → ℤ) (C : Finset (Fin (modulus m)))
    (hp : PrimeBlock m c C) (hm : MinimalZero (term m c) C) :
    ScalarPrimeBlock c C := by
  obtain ⟨p,g,r,A,hp,h5,hod,hn,hr,hA,hcard,he,habs⟩ := hp
  exact ⟨p,g,r,A,hn,hr,hp,h5,hod,hA,hcard,he,habs,
    block_sign_scalar c C p g r hp hod hn hr he hm.2.1⟩

theorem paired_scalar_partition (c : Fin m → ℤ)
    (h3 : ¬3∣modulus m) (hb : OddMoments.weight c≤10)
    (hz : Phase.freq (energy m) c=0) (hpure : NoMixed m c) :
    ∃ B : Finset (Finset (Fin (modulus m))), B.card≤4 ∧
      (∀ C∈B, C⊆support m c ∧ ScalarPrimeBlock c C) ∧
      (∀ i∈support m c, ∃ C∈B, i∈C) ∧
      (∀ C∈B, ∀ D∈B, C≠D → Disjoint C D) ∧
      (∀ C∈B, C.image (mirror m)∈B ∧ C.image (mirror m)≠C) := by
  obtain ⟨B,hB,hblocks,hcover,hdisj,hreflect⟩ :=
    paired_partition_minimal c h3 hb hz hpure
  exact ⟨B,hB,fun C hC =>
    ⟨(hblocks C hC).1,scalar_of_minimal c C (hblocks C hC).2.1
      (hblocks C hC).2.2⟩,hcover,hdisj,hreflect⟩

theorem normalized_scalar_unique (c : Fin m → ℤ) (p g r : ℕ)
    (hp : p.Prime) (hn : modulus m=g*p) (hr : r<g) (K L : ℤ)
    (hK : ∀ i : Fin p, EvenCosetTransport.coeff m c g p r hn hr i=K)
    (hL : ∀ i : Fin p, EvenCosetTransport.coeff m c g p r hn hr i=L) : K=L := by
  let i : Fin p := ⟨0,hp.pos⟩
  exact (hK i).symm.trans (hL i)

/-- OddMoments.weight is definitionally the absolute coefficient mass;
no separate assumption on the mass is required in the histogram result. -/
theorem pure_histogram_of_weight (c : Fin m → ℤ)
    (h3 : ¬3∣modulus m) (hb : OddMoments.weight c≤10)
    (hz : Phase.freq (energy m) c=0) (hpure : NoMixed m c)
    (hnz : ∃ i, c i≠0) :
    Stat c 5 1 0 0 ∨ Stat c 5 2 0 0 ∨
      Stat c 7 1 0 0 ∨ Stat c 5 1 5 1 :=
  pure_histogram c h3 hb hb hz hpure hnz

end PathUAM.EvenPrimePairMass
#print axioms PathUAM.EvenPrimePairMass.paired_partition_minimal
#print axioms PathUAM.EvenPrimePairMass.scalar_of_minimal
#print axioms PathUAM.EvenPrimePairMass.paired_scalar_partition
#print axioms PathUAM.EvenPrimePairMass.normalized_scalar_unique
#print axioms PathUAM.EvenPrimePairMass.pure_histogram_of_weight
