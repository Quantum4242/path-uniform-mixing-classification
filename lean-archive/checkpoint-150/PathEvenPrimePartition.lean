import PathUAM.PathEvenCenterGeometry
import PathUAM.PathZZZZZZZZZZZZZZZZZZZZZZZZZZZPrimePartition

/-! DP III §4.2. Full prime projective cosets and their inverse partners.
In an even ambient modulus both central residues must be excluded; the
coefficient magnitudes, rather than the signed projective coefficients,
are constant. This module does not assume reflection of the partition. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenPrimePartition
open EvenParity EvenProjective EvenBlockLocalization Localization

def residue (n g r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => i.val%g=r)

theorem residue_card (n g p r : ℕ) (hn : n=g*p) (hr : r<g) :
    (residue n g r).card=p := by
  classical
  unfold residue
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  have H := CosetArrayTransport.coset_sum n g p r hn hr (fun _ => (1:ℕ))
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using H

def PrimeBlock (m : ℕ) (c : Fin m → ℤ) (C : Finset (Fin (modulus m))) : Prop :=
  ∃ p g r A : ℕ, p.Prime ∧ 5≤p ∧ p%2=1 ∧ modulus m=g*p ∧ r<g ∧
    0<A ∧ C.card=p ∧ C=residue (modulus m) g r ∧
    (∀ i∈C, (lift m c i).natAbs=A)

/-- The genuine normalized prime case has the full ambient support and
one constant, positive absolute coefficient. -/
theorem prime_of_normal (m : ℕ) (c : Fin m → ℤ) (C : Finset (Fin (modulus m)))
    (hC : C⊆support m c) (p g r : ℕ) (E : Fin (modulus m) → ℕ)
    (a : Fin (modulus m) → ℤ) (w : ℂ) (hp : p.Prime) (hp5 : 5≤p)
    (hodd : p%2=1) (hn : modulus m=g*p) (hr : r<g)
    (hres : ∀ i∈C, i.val%g=r) (hEb : ∀ i∈C, E i<p)
    (hEi : ∀ i∈C, ∀ j∈C, E i=E j → i=j)
    (ha : ∀ i∈C, (a i).natAbs=(lift m c i).natAbs)
    (hw : IsPrimitiveRoot w p) (hm : MinimalZero (fun i => (a i:ℂ)*w^E i) C) :
    PrimeBlock m c C := by
  classical
  have hnz (i : Fin (modulus m)) (hi : i∈C) : a i≠0 := by
    intro h
    have H := ha i hi
    rw [h] at H
    exact ((mem_support m c i).mp (hC hi)) (Int.natAbs_eq_zero.mp H.symm)
  obtain ⟨hc,A,hA,hcoef,_⟩ := PureCycles.prime_block_full p hp hw C a E hEb hEi hnz hm
  have hs : C⊆residue (modulus m) g r := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hres i hi⟩
  have he : C=residue (modulus m) g r :=
    Finset.eq_of_subset_of_card_le hs (by rw [hc,residue_card _ _ _ _ hn hr])
  refine ⟨p,g,r,A.natAbs,hp,hp5,hodd,hn,hr,?_,hc,he,?_⟩
  · exact Nat.pos_of_ne_zero (fun h => hA (Int.natAbs_eq_zero.mp h))
  · intro i hi
    rw [← ha i hi,hcoef i hi]

/-- A genuinely reduced odd-conductor geometry is prime in the pure
branch. The reduced-coordinate variation is essential to this predicate;
mere containment in a composite coset does not make a block mixed. -/
def NoMixed (m : ℕ) (c : Fin m → ℤ) : Prop :=
  ∀ C : Finset (Fin (modulus m)), C⊆support m c → MinimalZero (term m c) C →
    ∀ d g r : ℕ, 1<d → d%2=1 → Squarefree d → modulus m=g*d → r<g →
      (∀ i∈C, i.val%g=r) →
      (∀ p : ℕ, p.Prime → p∣d → ∃ i∈C, ∃ j∈C, i.val%(g*p)≠j.val%(g*p)) →
      d.Prime

theorem actual_prime (m : ℕ) (c : Fin m → ℤ) (h3 : ¬3∣modulus m)
    (hpure : NoMixed m c) (C : Finset (Fin (modulus m))) (hC : C⊆support m c)
    (hm : MinimalZero (term m c) C) : PrimeBlock m c C := by
  obtain ⟨d,g,r,E,a,w,hd,hodd,hsq,hn,hr,hres,hEb,hEi,ha,hw,hmin,_,hred⟩ :=
    normalized_odd_block_reduced m c C hC hm
  have hp := hpure C hC hm d g r hd hodd hsq hn hr hres hred
  have h5 : 5≤d := by
    have H := hp.two_le
    by_contra! hh
    rcases (show d=2 ∨ d=3 ∨ d=4 by omega) with h|h|h
    · omega
    · exact h3 ⟨g,by rw [hn,h,mul_comm]⟩
    · rw [h] at hp
      norm_num at hp
  exact prime_of_normal m c C hC d g r E a w hp h5 hodd hn hr hres hEb hEi ha hw hmin

theorem noncentral (m : ℕ) (c : Fin m → ℤ) (C : Finset (Fin (modulus m)))
    (hC : C⊆support m c) (p g r : ℕ) (hodd : p%2=1)
    (hn : modulus m=g*p) (hr : r<g) (he : C=residue (modulus m) g r) :
    r≠0 ∧ 2*r≠g := by
  classical
  constructor
  · intro h
    have hi : (0 : Fin (modulus m))∈C := by
      rw [he]
      simp [residue,h]
    exact ((mem_support m c _).mp (hC hi)) (lift_fixed m c _ (Or.inl rfl))
  · intro h
    have hp : p=2*(p/2)+1 := by omega
    have hm : m+1=g*(p/2)+r := by
      have H : 2*(m+1)=g*p := hn
      have H' : g*p=2*(g*(p/2)+r) := by
        calc
          g*p=g*(2*(p/2)+1) := congrArg (fun x => g*x) hp
          _=2*(g*(p/2))+g := by ring
          _=2*(g*(p/2)+r) := by rw [← h]; ring
      omega
    let i : Fin (modulus m) := ⟨m+1,by unfold modulus; omega⟩
    have hi : i∈C := by
      rw [he]
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      change (m+1)%g=r
      rw [hm,add_comm]
      exact CosetGeometry.residue_of_normal g r (p/2) hr
    exact ((mem_support m c i).mp (hC hi)) (lift_fixed m c i (Or.inr rfl))

theorem pure_partition (m : ℕ) (c : Fin m → ℤ) (h3 : ¬3∣modulus m)
    (hb : OddMoments.weight c≤10) (hz : Phase.freq (energy m) c=0)
    (hpure : NoMixed m c) :
    ∃ B : Finset (Finset (Fin (modulus m))), B.card≤4 ∧
      (∀ C∈B, C⊆support m c ∧ PrimeBlock m c C) ∧
      (∀ i∈support m c, ∃ C∈B, i∈C) ∧
      (∀ C∈B, ∀ D∈B, C≠D → Disjoint C D) := by
  classical
  obtain ⟨B,hB,hcover,hdisj,hsum⟩ := PrimePartition.partition_exists (term m c)
    (support m c) ((lift_relation_iff m c).mpr hz)
  have hprime (C : Finset (Fin (modulus m))) (hC : C∈B) : PrimeBlock m c C :=
    actual_prime m c h3 hpure C (hB C hC).1 (hB C hC).2
  have hfloor : ∀ C∈B, 5≤C.card := by
    intro C hC
    obtain ⟨p,g,r,A,_,h5,_,_,_,_,hc,_,_⟩ := hprime C hC
    omega
  have H : (∑ C∈B, (5:ℕ))≤∑ C∈B,C.card := Finset.sum_le_sum hfloor
  rw [hsum] at H
  have H' : 5*B.card≤(support m c).card := by
    simpa [Finset.sum_const,nsmul_eq_mul,Nat.mul_comm] using H
  have hs := support_card_le m c
  exact ⟨B,by omega,fun C hC => ⟨(hB C hC).1,hprime C hC⟩,hcover,hdisj⟩

private theorem opposite_residue (n g p r x y : ℕ)
    (hn : n=g*p) (hr : r<g) (hr0 : r≠0) (hx : x%g=r)
    (hxy : x+y=n) : y%g=g-r := by
  have hg : 0<g := by omega
  have hmod : (x+y)%g=0 := by rw [hxy,hn]; simp
  rw [Nat.add_mod,hx] at hmod
  obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero hmod
  have hy := Nat.mod_lt y hg
  have hklt : k<2 := by
    by_contra! hnlt
    have H := Nat.mul_le_mul_left g hnlt
    omega
  have hk1 : k=1 := by
    by_contra hkne
    have hk0 : k=0 := by omega
    simp [hk0] at hk
    omega
  rw [hk1,mul_one] at hk
  omega

theorem reflected_coset (m : ℕ) (c : Fin m → ℤ) (C : Finset (Fin (modulus m)))
    (hC : C⊆support m c) (p g r : ℕ) (hn : modulus m=g*p)
    (hr : r<g) (h0 : r≠0) (he : C=residue (modulus m) g r) :
    C.image (mirror m)=residue (modulus m) g (g-r) := by
  classical
  have hs : C.image (mirror m)⊆residue (modulus m) g (g-r) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    have hj' := hj
    rw [he] at hj'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      opposite_residue _ g p r j.val (mirror m j).val hn hr h0
        (Finset.mem_filter.mp hj').2 (EvenCenterGeometry.mirror_sum m c j (hC hj))⟩
  apply Finset.eq_of_subset_of_card_le hs
  rw [EvenCenterGeometry.mirror_card m c C hC,he,residue_card _ _ _ _ hn hr,
    residue_card _ _ _ _ hn (show g-r<g by omega)]

/-- A reflected prime coset must be a different member of the original
partition, even though the minimal decomposition was arbitrary. -/
theorem reflected_partner (m : ℕ) (c : Fin m → ℤ)
    (B : Finset (Finset (Fin (modulus m)))) (hB : B.card≤4)
    (hblocks : ∀ C∈B, C⊆support m c ∧ PrimeBlock m c C)
    (hcover : ∀ i∈support m c, ∃ C∈B, i∈C)
    (C : Finset (Fin (modulus m))) (hC : C∈B) :
    C.image (mirror m)∈B ∧ C.image (mirror m)≠C := by
  classical
  obtain ⟨hCS,p,g,r,A,hp,hp5,hodd,hn,hr,hA,hcard,hcos,hcoeff⟩ := hblocks C hC
  obtain ⟨h0,hh⟩ := noncentral m c C hCS p g r hodd hn hr hcos
  let R := C.image (mirror m)
  have hRcard : R.card=C.card := EvenCenterGeometry.mirror_card m c C hCS
  have hRcos : R=residue (modulus m) g (g-r) := reflected_coset m c C hCS p g r hn hr h0 hcos
  have hRS : R⊆support m c := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact EvenCenterGeometry.mirror_mem m c j (hCS hj)
  let label (i : Fin (modulus m)) : Finset (Fin (modulus m)) :=
    if hi : i∈R then Classical.choose (hcover i (hRS hi)) else ∅
  have hlabel : ∀ i∈R, label i∈B ∧ i∈label i := by
    intro i hi
    simpa only [label,dif_pos hi] using Classical.choose_spec (hcover i (hRS hi))
  have hinter : ∀ D∈B, R≠D → ∀ x∈R, ∀ y∈R, x∈D → y∈D → x=y := by
    intro D hD hne x hx y hy hxD hyD
    obtain ⟨_,q,k,t,F,hq,hq5,hqodd,hn',ht,hF,hDcard,hDcos,hDcoeff⟩ := hblocks D hD
    rw [hRcos] at hx hy
    rw [hDcos] at hxD hyD
    have hxg := (Finset.mem_filter.mp hx).2
    have hyg := (Finset.mem_filter.mp hy).2
    have hxk := (Finset.mem_filter.mp hxD).2
    have hyk := (Finset.mem_filter.mp hyD).2
    by_cases hpq : p=q
    · have hn'' : modulus m=k*p := by simpa only [hpq] using hn'
      have hgk : g=k := mul_right_cancel₀ hp.ne_zero (hn.symm.trans hn'')
      subst k
      have hrt : g-r=t := hxg.symm.trans hxk
      exact (hne (by rw [hRcos,hDcos,hrt])).elim
    · apply Fin.ext
      exact CosetGeometry.distinct_prime_intersection (modulus m) g k p q x.val y.val
        (by unfold modulus; omega) hp hq hpq hn hn' x.isLt y.isLt
        (hxg.trans hyg.symm) (hxk.trans hyk.symm)
  obtain ⟨D,hD,hRD⟩ := PureCycles.partner_of_cover R id B label
    (by omega) hB hlabel hinter
  have hmem : R∈B := by rw [hRD]; exact hD
  have hres (i : Fin (modulus m)) (hi : i∈C) : i.val%g=r := by
    rw [hcos] at hi
    exact (Finset.mem_filter.mp hi).2
  have hdis := EvenCenterGeometry.noncentral_disjoint m c C hCS g p r hn hr hres h0 hh
  have hne : R≠C := by
    intro he
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<C.card by omega)
    exact (Finset.disjoint_left.mp hdis) hx (by rw [he]; exact hx)
  exact ⟨hmem,hne⟩

theorem paired_partition (m : ℕ) (c : Fin m → ℤ) (h3 : ¬3∣modulus m)
    (hb : OddMoments.weight c≤10) (hz : Phase.freq (energy m) c=0)
    (hpure : NoMixed m c) :
    ∃ B : Finset (Finset (Fin (modulus m))), B.card≤4 ∧
      (∀ C∈B, C⊆support m c ∧ PrimeBlock m c C) ∧
      (∀ i∈support m c, ∃ C∈B, i∈C) ∧
      (∀ C∈B, ∀ D∈B, C≠D → Disjoint C D) ∧
      (∀ C∈B, C.image (mirror m)∈B ∧ C.image (mirror m)≠C) := by
  obtain ⟨B,hB,hblocks,hcover,hdisj⟩ := pure_partition m c h3 hb hz hpure
  exact ⟨B,hB,hblocks,hcover,hdisj,fun C hC => reflected_partner m c B hB hblocks hcover C hC⟩

end PathUAM.EvenPrimePartition
#print axioms PathUAM.EvenPrimePartition.residue_card
#print axioms PathUAM.EvenPrimePartition.prime_of_normal
#print axioms PathUAM.EvenPrimePartition.actual_prime
#print axioms PathUAM.EvenPrimePartition.noncentral
#print axioms PathUAM.EvenPrimePartition.pure_partition
#print axioms PathUAM.EvenPrimePartition.reflected_coset
#print axioms PathUAM.EvenPrimePartition.reflected_partner
#print axioms PathUAM.EvenPrimePartition.paired_partition
