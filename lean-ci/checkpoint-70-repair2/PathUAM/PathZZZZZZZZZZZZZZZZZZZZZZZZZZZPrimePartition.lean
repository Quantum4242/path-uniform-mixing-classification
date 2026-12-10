import PathUAM.PathZZZZZZZZZZZZZZZZZZZZZZZZZZBlockLocalization

/-! DP I §3.2. A disjoint minimal decomposition can be represented by a
finite collection of blocks. For prime blocks, the normalized cycle fills
its entire ambient residue class. The reflected residue class must then be
one of the blocks of the same decomposition, even if no invariance of that
decomposition was assumed. -/
noncomputable section
namespace PathUAM.PrimePartition
open scoped BigOperators
open PathUAM.Localization PathUAM.OddCyclicLift PathUAM.BlockLocalization
open PathUAM.Conductor385Closure PathUAM.OddMoments

local instance (m : ℕ) : NeZero (2*m+1) := ⟨by omega⟩

/-- Extract a collection from the binary decomposition, retaining the
cover, minimality, pairwise disjointness and total support count. -/
theorem partition_exists {I G : Type*} [DecidableEq I] [AddCommGroup G]
    (f : I → G) (S : Finset I) (hz : (∑ i ∈ S, f i)=0) :
    ∃ B : Finset (Finset I),
      (∀ C ∈ B, C ⊆ S ∧ MinimalZero f C) ∧
      (∀ i ∈ S, ∃ C ∈ B, i ∈ C) ∧
      (∀ C ∈ B, ∀ D ∈ B, C ≠ D → Disjoint C D) ∧
      (∑ C ∈ B, C.card)=S.card := by
  classical
  have hd := decomposition_exists f S hz
  clear hz
  induction hd with
  | empty => exact ⟨∅,by simp,by simp,by simp,by simp⟩
  | leaf C hm =>
      refine ⟨{C},?_,?_,?_,by simp⟩
      · intro D hD
        have he : D=C := Finset.mem_singleton.mp hD
        subst D
        exact ⟨fun _ hi => hi,hm⟩
      · intro i hi
        exact ⟨C,by simp,hi⟩
      · intro D hD E hE hne
        have hD' : D=C := Finset.mem_singleton.mp hD
        have hE' : E=C := Finset.mem_singleton.mp hE
        exact (hne (hD'.trans hE'.symm)).elim
  | join U V huv hu hv ihu ihv =>
      obtain ⟨A,hA,hAc,hAd,hAs⟩ := ihu
      obtain ⟨B,hB,hBc,hBd,hBs⟩ := ihv
      have cross : ∀ C ∈ A, ∀ D ∈ B, Disjoint C D := by
        intro C hC D hD
        rw [Finset.disjoint_left]
        intro x hx hy
        exact (Finset.disjoint_left.mp huv) ((hA C hC).1 hx) ((hB D hD).1 hy)
      have hab : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro C hCA hCB
        obtain ⟨x,hx⟩ := (hA C hCA).2.1
        exact (Finset.disjoint_left.mp (cross C hCA C hCB)) hx hx
      refine ⟨A∪B,?_,?_,?_,?_⟩
      · intro C hC
        rcases Finset.mem_union.mp hC with hc|hc
        · exact ⟨fun i hi => Finset.mem_union.mpr (Or.inl ((hA C hc).1 hi)),(hA C hc).2⟩
        · exact ⟨fun i hi => Finset.mem_union.mpr (Or.inr ((hB C hc).1 hi)),(hB C hc).2⟩
      · intro i hi
        rcases Finset.mem_union.mp hi with hi|hi
        · obtain ⟨C,hC,hic⟩ := hAc i hi
          exact ⟨C,Finset.mem_union.mpr (Or.inl hC),hic⟩
        · obtain ⟨C,hC,hic⟩ := hBc i hi
          exact ⟨C,Finset.mem_union.mpr (Or.inr hC),hic⟩
      · intro C hC D hD hne
        rcases Finset.mem_union.mp hC with hc|hc <;> rcases Finset.mem_union.mp hD with hd|hd
        · exact hAd C hc D hd hne
        · exact cross C hc D hd
        · exact (cross D hd C hc).symm
        · exact hBd C hc D hd hne
      · rw [Finset.sum_union hab,hAs,hBs,Finset.card_union_of_disjoint huv]

/-- A full normalized prime cycle in a nonzero ambient coset. -/
def PrimeBlock (m : ℕ) (c : Fin m → ℤ) (C : Finset (Fin (2*m+1))) : Prop :=
  ∃ p g r : ℕ, ∃ A : ℤ,
    p.Prime ∧ 5≤p ∧ 2*m+1=g*p ∧ r<g ∧ r≠0 ∧ A≠0 ∧ C.card=p ∧
    (∀ i, i ∈ C ↔ i.val%g=r) ∧ (∀ i ∈ C, lift m c i=A)

private theorem mod_normal (n g p r x : ℕ) (hn : n=g*p) (hr : r<g)
    (hx : x<n) (he : x%g=r) : x=r+g*(x/g) ∧ x/g<p := by
  have h := Nat.div_add_mod x g
  rw [he] at h
  have hx' : x=r+g*(x/g) := by
    calc
      x = g*(x/g)+r := h.symm
      _ = r+g*(x/g) := Nat.add_comm _ _
  refine ⟨hx',?_⟩
  by_contra! hge
  have H := Nat.mul_le_mul_left g hge
  rw [← hn] at H
  omega

/-- The normalized prime case really fills the ambient coset and its
coefficient is constant, not merely a subset of a prime cycle. -/
theorem prime_of_normal (m : ℕ) (c : Fin m → ℤ) (C : Finset (Fin (2*m+1)))
    (hC : C ⊆ support m c) (p g r : ℕ) (E : Fin (2*m+1) → ℕ)
    (hp : p.Prime) (hp5 : 5≤p) (hn : 2*m+1=g*p) (hr : r<g)
    (hE : ∀ i ∈ C, i.val=r+g*E i) (hEb : ∀ i ∈ C, E i<p)
    (hEi : ∀ i ∈ C, ∀ j ∈ C, E i=E j → i=j)
    (hw : IsPrimitiveRoot ((root m)^g) p)
    (hm : MinimalZero (fun i => (lift m c i : ℂ)*((root m)^g)^E i) C) :
    PrimeBlock m c C := by
  classical
  obtain ⟨hc,A,hA,hcoeff,hfull⟩ := PathUAM.PureCycles.prime_block_full p hp hw C (lift m c) E
    hEb hEi (fun i hi => (mem_support m c i).mp (hC hi)) hm
  have hcos (i : Fin (2*m+1)) : i ∈ C ↔ i.val%g=r := by
    constructor
    · intro hi
      rw [hE i hi]
      exact PathUAM.CosetGeometry.residue_of_normal g r (E i) hr
    · intro hi
      obtain ⟨he,hb⟩ := mod_normal (2*m+1) g p r i.val hn hr i.isLt hi
      obtain ⟨j,hj,hje⟩ := hfull ⟨i.val/g,hb⟩
      have hij : j=i := Fin.ext (by rw [hE j hj,hje]; exact he.symm)
      simpa only [hij] using hj
  have hr0 : r≠0 := by
    intro hz
    have hi : (0 : Fin (2*m+1)) ∈ C := (hcos 0).mpr (by simp [hz])
    exact (mem_support m c 0).mp (hC hi) (lift_zero m c)
  exact ⟨p,g,r,A,hp,hp5,hn,hr,hr0,hA,hc,hcos,hcoeff⟩

/-- A genuinely reduced mixed block, not just a prime block that happens
also to be contained in a larger composite coset. -/
def MixedBlock (m : ℕ) (c : Fin m → ℤ) (C : Finset (Fin (2*m+1))) : Prop :=
  ∃ p g r : ℕ, ∃ E : Fin (2*m+1) → ℕ,
    (p=35 ∨ p=55 ∨ p=65 ∨ p=85 ∨ p=77 ∨ p=91) ∧
    2*m+1=g*p ∧ r<g ∧ (∀ i ∈ C, i.val=r+g*E i) ∧
    (∀ i ∈ C, E i<p) ∧
    (∀ q : ℕ, q.Prime → q ∣ p → ∃ i ∈ C, ∃ j ∈ C, E i%q ≠ E j%q)

/-- Actual minimal blocks are full prime cosets or genuinely reduced mixed
blocks. The mixed branch retains the reduced-coordinate variation. -/
theorem prime_or_mixed (m : ℕ) (c : Fin m → ℤ) (h3 : ¬ 3 ∣ 2*m+1)
    (hb : weight c≤10) (hz : Phase.freq (energy m) c=0)
    (C : Finset (Fin (2*m+1))) (hC : C ⊆ support m c)
    (hm : MinimalZero (term m c) C) :
    PrimeBlock m c C ∨ MixedBlock m c C := by
  classical
  obtain ⟨p,g,r,E,hclass,hp,hn,hr,hsq,hE,hEb,hEi,hw,hmZ,hred⟩ :=
    real_block_inventory m c h3 hb hz C hC hm
  rcases hclass with hp'|hmix
  · left
    have hf : 5≤p := by
      have hd : p ∣ 2*m+1 := ⟨g,by rw [hn,mul_comm]⟩
      have hp2 := hp'.two_le
      by_contra! hl
      have hc : p=2 ∨ p=3 ∨ p=4 := by omega
      rcases hc with rfl|rfl|rfl
      · obtain ⟨a,ha⟩ := hd; omega
      · exact h3 hd
      · norm_num at hp'
    exact prime_of_normal m c C hC p g r E hp' hf hn hr hE hEb hEi hw hmZ
  · right
    exact ⟨p,g,r,E,hmix,hn,hr,hE,hEb,hred⟩

/-- The branch where no mixed minimal block occurs yields a partition by
at most four full noncentral prime cosets. -/
theorem pure_partition (m : ℕ) (c : Fin m → ℤ) (h3 : ¬ 3 ∣ 2*m+1)
    (hb : weight c≤10) (hz : Phase.freq (energy m) c=0)
    (hnomix : ∀ C : Finset (Fin (2*m+1)), C ⊆ support m c → MinimalZero (term m c) C →
      ¬ MixedBlock m c C) :
    ∃ B : Finset (Finset (Fin (2*m+1))), B.card≤4 ∧
      (∀ C ∈ B, C ⊆ support m c ∧ PrimeBlock m c C) ∧
      (∀ i ∈ support m c, ∃ C ∈ B, i ∈ C) ∧
      (∀ C ∈ B, ∀ D ∈ B, C≠D → Disjoint C D) := by
  classical
  obtain ⟨B,hB,hcover,hdisj,hsum⟩ := partition_exists (term m c) (support m c) (lift_relation m c hz)
  have hp (C : Finset (Fin (2*m+1))) (hC : C ∈ B) : PrimeBlock m c C := by
    obtain ⟨hs,hm⟩ := hB C hC
    rcases prime_or_mixed m c h3 hb hz C hs hm with H|H
    · exact H
    · exact (hnomix C hs hm H).elim
  have hfloor : ∀ C ∈ B, 5≤C.card := by
    intro C hC
    obtain ⟨p,g,r,A,_,hp5,_,_,_,_,hc,_,_⟩ := hp C hC
    omega
  have h5 : (∑ C ∈ B, (5:ℕ)) ≤ ∑ C ∈ B, C.card := Finset.sum_le_sum hfloor
  rw [hsum] at h5
  have h5card : 5 * B.card ≤ (support m c).card := by
    simpa [Finset.sum_const, nsmul_eq_mul, Nat.mul_comm] using h5
  have hsize : (support m c).card ≤ ∑ i ∈ support m c, (lift m c i).natAbs := by
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_le_sum
    intro i hi
    have h := (mem_support m c i).mp hi
    omega
  rw [lift_weight] at hsize
  exact ⟨B,by omega,fun C hC => ⟨(hB C hC).1,hp C hC⟩,hcover,hdisj⟩

/-- Inversion of a nonzero residue in an ambient multiple of g. -/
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

private theorem reflect_inv (m : ℕ) : Function.Involutive (reflect (2*m+1)) := by
  intro i
  by_cases h : i.val=0
  · have hi : i=0 := Fin.ext h
    subst i
    have he : reflect (2*m+1) (0 : Fin (2*m+1)) = 0 := by
      apply Fin.ext
      simp [reflect]
    rw [he,he]
  · obtain ⟨⟨j,b⟩,rfl⟩ := idx_surj_nonzero m i h
    rw [reflect_idx,reflect_idx]
    cases b <;> rfl

private theorem reflect_sum (m : ℕ) (i : Fin (2*m+1)) (h : i.val≠0) :
    i.val+(reflect (2*m+1) i).val=2*m+1 := by
  have hi := i.isLt
  change i.val+(2*m+1-i.val)%(2*m+1)=2*m+1
  rw [Nat.mod_eq_of_lt (show 2*m+1-i.val<2*m+1 by omega)]
  omega

/-- The reflected full prime coset has the complementary nonzero residue. -/
theorem reflected_coset (m : ℕ) (C : Finset (Fin (2*m+1)))
    (p g r : ℕ) (hn : 2*m+1=g*p) (hr : r<g) (hr0 : r≠0)
    (hC : ∀ i, i ∈ C ↔ i.val%g=r) :
    ∀ i, i ∈ C.image (reflect (2*m+1)) ↔ i.val%g=g-r := by
  classical
  intro i
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    have hres := (hC j).mp hj
    have hnz : j.val≠0 := by
      intro hz
      have he : 0=r := by simpa only [hz,Nat.zero_mod] using hres
      exact hr0 he.symm
    exact opposite_residue (2*m+1) g p r j.val (reflect (2*m+1) j).val
      hn hr hr0 hres (reflect_sum m j hnz)
  · intro hi
    have hnr : g-r≠0 := by omega
    have hnz : i.val≠0 := by
      intro hz
      have he : 0=g-r := by simpa only [hz,Nat.zero_mod] using hi
      exact hnr he.symm
    have he := opposite_residue (2*m+1) g p (g-r) i.val (reflect (2*m+1) i).val
      hn (by omega) hnr hi (reflect_sum m i hnz)
    have hj : reflect (2*m+1) i ∈ C := (hC _).mpr (by omega)
    exact Finset.mem_image.mpr ⟨_,hj,reflect_inv m i⟩

/-- Pairing follows from the actual prime partition and reflection of its
support. It does not assume the original partition is inversion invariant. -/
theorem reflected_partner (m : ℕ) (c : Fin m → ℤ)
    (B : Finset (Finset (Fin (2*m+1)))) (hB : B.card≤4)
    (hblocks : ∀ C ∈ B, C ⊆ support m c ∧ PrimeBlock m c C)
    (hcover : ∀ i ∈ support m c, ∃ C ∈ B, i ∈ C)
    (C : Finset (Fin (2*m+1))) (hC : C ∈ B) :
    C.image (reflect (2*m+1)) ∈ B ∧ C.image (reflect (2*m+1)) ≠ C := by
  classical
  obtain ⟨hCS,p,g,r,A,hp,hp5,hn,hr,hr0,hA,hcard,hcos,hcoeff⟩ := hblocks C hC
  let R := C.image (reflect (2*m+1))
  have hRcard : R.card=C.card := Finset.card_image_of_injOn
    (fun _ _ _ _ he => (reflect_inv m).injective he)
  have hRcos := reflected_coset m C p g r hn hr hr0 hcos
  have hRS : R ⊆ support m c := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    apply (mem_support m c _).mpr
    rw [lift_even]
    exact (mem_support m c j).mp (hCS hj)
  let label (i : Fin (2*m+1)) : Finset (Fin (2*m+1)) :=
    if hi : i∈R then Classical.choose (hcover i (hRS hi)) else ∅
  have hlabel : ∀ i ∈ R, label i ∈ B ∧ i ∈ label i := by
    intro i hi
    simpa only [label,dif_pos hi] using Classical.choose_spec (hcover i (hRS hi))
  have hinter : ∀ D ∈ B, R≠D → ∀ x ∈ R, ∀ y ∈ R, x∈D → y∈D → x=y := by
    intro D hD hne x hx y hy hxD hyD
    obtain ⟨_,q,k,t,F,hq,hq5,hn',ht,ht0,hF,hDcard,hDcos,hDcoeff⟩ := hblocks D hD
    have hxg := (hRcos x).mp hx
    have hyg := (hRcos y).mp hy
    have hxk := (hDcos x).mp hxD
    have hyk := (hDcos y).mp hyD
    by_cases hpq : p=q
    · have hn'' : 2*m+1=k*p := by simpa only [hpq] using hn'
      have hgk : g=k := mul_right_cancel₀ hp.ne_zero (hn.symm.trans hn'')
      subst k
      have hrt : g-r=t := hxg.symm.trans hxk
      exfalso
      apply hne
      ext i
      exact (hRcos i).trans (by rw [hrt]; exact (hDcos i).symm)
    · apply Fin.ext
      exact PathUAM.CosetGeometry.distinct_prime_intersection (2*m+1) g k p q x.val y.val
        (by omega) hp hq hpq hn hn' x.isLt y.isLt (hxg.trans hyg.symm) (hxk.trans hyk.symm)
  obtain ⟨D,hD,hRD⟩ := PathUAM.PureCycles.partner_of_cover R id B label
    (by omega) hB hlabel hinter
  have hmem : R∈B := by rw [hRD]; exact hD
  have hne : R≠C := by
    intro he
    have hpos : 0<C.card := by omega
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hpos
    have hxR : reflect (2*m+1) x ∈ R := Finset.mem_image.mpr ⟨x,hx,rfl⟩
    have hxC : reflect (2*m+1) x ∈ C := by rw [← he]; exact hxR
    have hres := (hcos x).mp hx
    have hnz : x.val≠0 := by
      intro hz
      have he : 0=r := by simpa only [hz,Nat.zero_mod] using hres
      exact hr0 he.symm
    exact hr0 (PathUAM.CosetGeometry.center_of_pair (2*m+1) g p r x.val
      (reflect (2*m+1) x).val (by omega) hn hr hres ((hcos _).mp hxC) (reflect_sum m x hnz))
  exact ⟨hmem,hne⟩

/-- The genuine pure-conductor branch has a disjoint covering by at most
four full prime blocks, paired without fixed blocks by inversion. -/
theorem paired_partition (m : ℕ) (c : Fin m → ℤ) (h3 : ¬ 3 ∣ 2*m+1)
    (hb : weight c≤10) (hz : Phase.freq (energy m) c=0)
    (hnomix : ∀ C : Finset (Fin (2*m+1)), C ⊆ support m c →
      MinimalZero (term m c) C → ¬ MixedBlock m c C) :
    ∃ B : Finset (Finset (Fin (2*m+1))), B.card≤4 ∧
      (∀ C ∈ B, C ⊆ support m c ∧ PrimeBlock m c C) ∧
      (∀ i ∈ support m c, ∃ C ∈ B, i ∈ C) ∧
      (∀ C ∈ B, ∀ D ∈ B, C≠D → Disjoint C D) ∧
      (∀ C ∈ B, C.image (reflect (2*m+1)) ∈ B ∧ C.image (reflect (2*m+1)) ≠ C) := by
  classical
  obtain ⟨B,hB,hblocks,hcover,hdisj⟩ := pure_partition m c h3 hb hz hnomix
  exact ⟨B,hB,hblocks,hcover,hdisj,fun C hC => reflected_partner m c B hB hblocks hcover C hC⟩

#print axioms partition_exists
#print axioms prime_of_normal
#print axioms prime_or_mixed
#print axioms pure_partition
#print axioms reflected_coset
#print axioms reflected_partner
#print axioms paired_partition
end PathUAM.PrimePartition
