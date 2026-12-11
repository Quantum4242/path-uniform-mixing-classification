import PathUAM.PathZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZCentralMixedTransport

/-! Part I §3.3: inject the actual positive-charge central relation families
into a singleton (77) and the five omitted half-column indices (55).
The support localization and nonzero-axis conditions are retained explicitly. -/
namespace PathUAM.CentralMixedCount
open scoped BigOperators
open OddCyclicLift Conductor385Closure CosetArrayTransport CentralHalfTransport
open CentralMixedTransport

local instance (n : ℕ) : NeZero (2*n+1) := ⟨by omega⟩

def arr (m r s g : ℕ) (c : Fin m → ℤ)
    (hn : 2*m+1=g*((2*r+1)*(2*s+1))) (hg : 0<g)
    (i : Fin (2*r+1)) (j : Fin (2*s+1)) : ℤ :=
  lift m c (embed (2*m+1) g ((2*r+1)*(2*s+1)) 0 hn hg
    (ResidueCoordinates.index (2*r+1) (2*s+1) (i,j)))

def halfA (m r s g : ℕ) (c : Fin m → ℤ)
    (hn : 2*m+1=g*((2*r+1)*(2*s+1))) (hg : 0<g) : Fin r → ℤ :=
  fun i => arr m r s g c hn hg (idx r (i,false)) 0

def halfB (m r s g : ℕ) (c : Fin m → ℤ)
    (hn : 2*m+1=g*((2*r+1)*(2*s+1))) (hg : 0<g) : Fin s → ℤ :=
  fun j => arr m r s g c hn hg 0 (idx s (j,false))

def Centered (m r s g : ℕ) (c : Fin m → ℤ)
    (hn : 2*m+1=g*((2*r+1)*(2*s+1))) (hg : 0<g) : Prop :=
  (∀ j ∈ support m c, j.val%g=0) ∧
  (∀ i j, arr m r s g c hn hg i j = arr m r s g c hn hg i 0 + arr m r s g c hn hg 0 j)

/-- Values on the positive half and at zero determine an even odd-cycle axis. -/
theorem even_ext (n : ℕ) (a b : Fin (2*n+1) → ℤ)
    (ha : ∀ i, a (reflect (2*n+1) i)=a i)
    (hb : ∀ i, b (reflect (2*n+1) i)=b i)
    (h0 : a 0=b 0) (hh : ∀ i : Fin n, a (idx n (i,false))=b (idx n (i,false))) :
    a=b := by
  funext j
  by_cases hj : j.val=0
  · have he : j=0 := by
      apply Fin.ext
      change j.val = 0
      exact hj
    simpa only [he] using h0
  · obtain ⟨⟨i,t⟩,rfl⟩ := idx_surj_nonzero n j hj
    cases t
    · exact hh i
    · have h1 := ha (idx n (i,false))
      have h2 := hb (idx n (i,false))
      rw [reflect_idx] at h1 h2
      exact h1.trans ((hh i).trans h2.symm)

/-- Equal canonical half-axis data give equal ambient spectral vectors,
not merely equal distributions of coefficients. -/
theorem centered_injective (m r s g : ℕ) (hn : 2*m+1=g*((2*r+1)*(2*s+1)))
    (hg : 0<g) (hc : (2*r+1).Coprime (2*s+1)) (c d : Fin m → ℤ)
    (hc0 : Centered m r s g c hn hg) (hd0 : Centered m r s g d hn hg)
    (hA : halfA m r s g c hn hg = halfA m r s g d hn hg)
    (hB : halfB m r s g c hn hg = halfB m r s g d hn hg) : c=d := by
  have haxesC := actual_axes m r s g c hn hg
  have haxesD := actual_axes m r s g d hn hg
  change arr m r s g c hn hg 0 0=0 ∧
    (∀ i, arr m r s g c hn hg (reflect (2*r+1) i) 0=arr m r s g c hn hg i 0) ∧
    (∀ j, arr m r s g c hn hg 0 (reflect (2*s+1) j)=arr m r s g c hn hg 0 j) at haxesC
  change arr m r s g d hn hg 0 0=0 ∧
    (∀ i, arr m r s g d hn hg (reflect (2*r+1) i) 0=arr m r s g d hn hg i 0) ∧
    (∀ j, arr m r s g d hn hg 0 (reflect (2*s+1) j)=arr m r s g d hn hg 0 j) at haxesD
  obtain ⟨hc00,hca,hcb⟩ := haxesC
  obtain ⟨hd00,hda,hdb⟩ := haxesD
  have ea := even_ext r (fun i => arr m r s g c hn hg i 0)
    (fun i => arr m r s g d hn hg i 0) hca hda (hc00.trans hd00.symm) (congrFun hA)
  have eb := even_ext s (fun j => arr m r s g c hn hg 0 j)
    (fun j => arr m r s g d hn hg 0 j) hcb hdb (hc00.trans hd00.symm) (congrFun hB)
  have eall (i : Fin (2*r+1)) (j : Fin (2*s+1)) :
      arr m r s g c hn hg i j=arr m r s g d hn hg i j := by
    rw [hc0.2 i j,hd0.2 i j,congrFun ea i,congrFun eb j]
  have elift (j : Fin (2*m+1)) : lift m c j=lift m d j := by
    by_cases hj : j.val%g=0
    · obtain ⟨k,hk⟩ := embed_surjective_on (2*m+1) g ((2*r+1)*(2*s+1)) 0 hn hg j hj
      obtain ⟨⟨i,l⟩,hil⟩ := (ResidueCoordinates.index_bijective (2*r+1) (2*s+1) hc).surjective k
      rw [← hk,← hil]
      exact eall i l
    · have hzC : lift m c j=0 := by
        by_contra h
        exact hj (hc0.1 j ((mem_support m c j).mpr h))
      have hzD : lift m d j=0 := by
        by_contra h
        exact hj (hd0.1 j ((mem_support m d j).mpr h))
      rw [hzC,hzD]
  funext i
  simpa only [lift_idx] using elift (idx m (i,false))

/-- Every nonzero relevant central 77 shape with the forced orientation
is the same vector in a fixed ambient modulus. -/
theorem count77 (m g : ℕ) (hn : 2*m+1=g*((2*3+1)*(2*5+1))) (hg : 0<g)
    (S : Finset (Fin m → ℤ))
    (hS : ∀ c ∈ S, Centered m 3 5 g c hn hg ∧
      (∀ i, halfA m 3 5 g c hn hg i= -1) ∧ (∀ j, halfB m 3 5 g c hn hg j=1)) :
    S.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro c hc d hd
  obtain ⟨hcc,hca,hcb⟩ := hS c hc
  obtain ⟨hdd,hda,hdb⟩ := hS d hd
  exact centered_injective m 3 5 g hn hg (by decide) c d hcc hdd
    (funext fun i => (hca i).trans (hda i).symm)
    (funext fun j => (hcb j).trans (hdb j).symm)

/-- A five-entry axis with four active entries and values 0 or -1 is
specified by its unique omitted coordinate. -/
theorem omitted_axis (b : Fin 5 → ℤ) (hb : ∀ j, b j=0 ∨ b j= -1)
    (hcard : (CentralMixed.active b).card=4) :
    ∃ k : Fin 5, b=(fun j => if j=k then 0 else -1) := by
  classical
  let T := Finset.univ \ CentralMixed.active b
  have hT : T.card=1 := by
    have hh := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (CentralMixed.active b))
    change T.card + (CentralMixed.active b).card = (Finset.univ : Finset (Fin 5)).card at hh
    rw [hcard] at hh
    simp only [Finset.card_univ, Fintype.card_fin] at hh
    omega
  obtain ⟨k,hk⟩ := Finset.card_eq_one.mp hT
  refine ⟨k,funext fun j => ?_⟩
  have hz : b j=0 ↔ j=k := by
    have hmem : j ∈ T ↔ b j=0 := by simp [T,CentralMixed.active]
    rw [hk,Finset.mem_singleton] at hmem
    exact hmem.symm
  by_cases he : j=k
  · rw [if_pos he]
    exact hz.mpr he
  · rw [if_neg he]
    exact (hb j).resolve_left (fun h => he (hz.mp h))

/-- Type III injects into the five possible omitted columns. -/
theorem count55 (m g : ℕ) (hn : 2*m+1=g*((2*2+1)*(2*5+1))) (hg : 0<g)
    (S : Finset (Fin m → ℤ))
    (hS : ∀ c ∈ S, Centered m 2 5 g c hn hg ∧
      (∀ i, halfA m 2 5 g c hn hg i=1) ∧
      (∀ j, halfB m 2 5 g c hn hg j=0 ∨ halfB m 2 5 g c hn hg j= -1) ∧
      (CentralMixed.active (halfB m 2 5 g c hn hg)).card=4) : S.card ≤ 5 := by
  classical
  let T : Finset (Fin 5 → ℤ) := Finset.univ.image (fun k : Fin 5 => fun j => if j=k then 0 else -1)
  have hN : S.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun c => halfB m 2 5 g c hn hg)
    · intro c hc
      obtain ⟨_,_,hb,hcard⟩ := hS c hc
      obtain ⟨k,hk⟩ := omitted_axis _ hb hcard
      exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,hk.symm⟩
    · intro c hc d hd he
      obtain ⟨hcc,hca,_,_⟩ := hS c hc
      obtain ⟨hdd,hda,_,_⟩ := hS d hd
      exact centered_injective m 2 5 g hn hg (by decide) c d hcc hdd
        (funext fun i => (hca i).trans (hda i).symm) he
  have hT : T.card ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_image_le
  exact hN.trans (by simpa using hT)

/-- Recover the centered additive condition from the actual spectral zero
relation; this uses the same cyclotomic kernel as the statistic transport. -/
theorem centered_of_freq (m r s g : ℕ) (c : Fin m → ℤ)
    (hn : 2*m+1=g*((2*r+1)*(2*s+1))) (hg : 0<g)
    (hp : (2*r+1).Prime) (hq : (2*s+1).Prime) (hc : (2*r+1).Coprime (2*s+1))
    (hw : IsPrimitiveRoot ((BlockLocalization.root m)^g) ((2*r+1)*(2*s+1)))
    (hs : ∀ j ∈ support m c, j.val%g=0)
    (hz : Phase.freq (OddMoments.energy m) c=0) : Centered m r s g c hn hg := by
  have hzero : (∑ j ∈ support m c, if j.val%g=0 then BlockLocalization.term m c j else 0)=0 := by
    calc
      _ = ∑ j ∈ support m c, BlockLocalization.term m c j := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [if_pos (hs j hj)]
      _ = 0 := lift_relation m c hz
  have hadd : ∃ a : Fin (2*r+1) → ℤ, ∃ b : Fin (2*s+1) → ℤ,
      ∀ i j, arr m r s g c hn hg i j=a i+b j :=
    additive_coset m c g (2*r+1) (2*s+1) 0 hp hq hc hn hg hw hzero
  exact ⟨hs, normalized_axes (arr m r s g c hn hg) (actual_axes m r s g c hn hg).1 hadd⟩

/-- Retain the actual canonical axes in the two positive-charge cases,
so that the counting lemmas need no extra reconstruction hypothesis. -/
theorem actual_patterns (m r s g : ℕ) (c : Fin m → ℤ)
    (hn : 2*m+1=g*((2*r+1)*(2*s+1))) (hg : 0<g)
    (hc : (2*r+1).Coprime (2*s+1)) (hcen : Centered m r s g c hn hg)
    (hC : CentralMixed.Conductors r s)
    (ha : 1 ≤ (CentralMixed.active (halfA m r s g c hn hg)).card)
    (hb : 1 ≤ (CentralMixed.active (halfB m r s g c hn hg)).card)
    (hrel : OddSupport.Relevant c) :
    let a := halfA m r s g c hn hg
    let b := halfB m r s g c hn hg
    (r=3 ∧ s=5 ∧ (∀ i, a i= -1) ∧ (∀ j, b j=1)) ∨
    (r=2 ∧ s=5 ∧ (∀ i, a i=1) ∧ (∀ j, b j=0 ∨ b j= -1) ∧ (CentralMixed.active b).card=4) := by
  let a := halfA m r s g c hn hg
  let b := halfB m r s g c hn hg
  change (r=3 ∧ s=5 ∧ (∀ i, a i= -1) ∧ (∀ j, b j=1)) ∨
    (r=2 ∧ s=5 ∧ (∀ i, a i=1) ∧ (∀ j, b j=0 ∨ b j= -1) ∧ (CentralMixed.active b).card=4)
  obtain ⟨h00,hea,heb⟩ := actual_axes m r s g c hn hg
  have hstat (F : ℤ → ℤ) (hF : F 0=0) : (∑ i, F (c i)) = halfStat a b F :=
    central_statistic m r s g c hn hg hc hcen.1
      (fun i => arr m r s g c hn hg i 0) (fun j => arr m r s g c hn hg 0 j)
      h00 h00 hea heb hcen.2 F hF
  have hw0 : (OddMoments.weight c : ℤ) = ∑ i, |c i| := by
    unfold OddMoments.weight
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 ≤ c i
    · rw [abs_of_nonneg hi]
      exact Int.natAbs_of_nonneg hi
    · have hi' : c i ≤ 0 := by omega
      rw [abs_of_nonpos hi']
      exact Int.ofNat_natAbs_of_nonpos hi'
  have hw : (OddMoments.weight c : ℤ)=CentralMixed.weight a b :=
    hw0.trans (hstat (fun z => |z|) (by norm_num))
  have hq0 : halfStat a b id = CentralMixed.charge a b := by
    unfold halfStat CentralMixed.charge
    simp only [id_eq,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,← Finset.sum_mul,← Finset.mul_sum]
    ring
  have hq : FreeMoments.charge c=CentralMixed.charge a b :=
    (hstat id rfl).trans hq0
  obtain ⟨hL,hE,hQ⟩ := hrel
  have hL' : CentralMixed.weight a b ≤ 10 := by omega
  have hE' : CentralMixed.weight a b % 2=0 := by omega
  have hQ' : CentralMixed.charge a b=2 ∨ CentralMixed.charge a b=0 := by omega
  obtain ⟨A,haA,hbA,hcases⟩ := CentralMixed.classify a b hC ha hb hL' hE' hQ'
  rcases hcases with hh|hh
  · obtain ⟨hr,hs,hu,hv,hA,_,_⟩ := hh
    have hfa := full_axis a A haA (hu.trans hr.symm)
    have hfb := full_axis b (-A) hbA (hv.trans hs.symm)
    exact Or.inl ⟨hr,hs,fun i => (hfa i).trans hA,fun j => by rw [hfb j,hA] <;> norm_num⟩
  · obtain ⟨hr,hs,hu,hv,hA,_,_⟩ := hh
    have hfa := full_axis a A haA (hu.trans hr.symm)
    exact Or.inr ⟨hr,hs,fun i => (hfa i).trans hA,fun j => by simpa only [hA] using hbA j,hv⟩

#print axioms even_ext
#print axioms centered_injective
#print axioms count77
#print axioms omitted_axis
#print axioms count55
#print axioms centered_of_freq
#print axioms actual_patterns
end PathUAM.CentralMixedCount
