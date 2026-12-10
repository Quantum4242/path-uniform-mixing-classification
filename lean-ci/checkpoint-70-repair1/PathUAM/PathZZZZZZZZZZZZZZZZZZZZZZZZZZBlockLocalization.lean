import PathUAM.PathZZZZZZZZZZZZZZZZZZZZZZZZZOddCyclicLift
import PathUAM.PathZZZZZZZZZZZZZZZZZZZZZZCosetGeometry

/-! DP I §3.2–3.4. Keep the chosen mixed block fixed and decompose its
zero-sum complement. This avoids incorrectly treating overlapping minimal
zero sums as disjoint. Transport the conductor inventory to a localization
statement for the entire actual spectral relation. -/
noncomputable section
namespace PathUAM.BlockLocalization
open scoped BigOperators
open PathUAM.Localization PathUAM.OddMoments PathUAM.OddCyclicLift
open PathUAM.Conductor385Closure

local instance (m : ℕ) : NeZero (2*m+1) := ⟨by omega⟩

def root (m : ℕ) : ℂ := Complex.exp (2*Real.pi*Complex.I / (2*m+1 : ℕ))
def term (m : ℕ) (c : Fin m → ℤ) (i : Fin (2*m+1)) : ℂ :=
  (lift m c i : ℂ) * (root m)^i.val

def Shape (d k : ℕ) : Prop :=
  (d.Prime ∧ 5 ≤ d ∧ k=d) ∨
  (d=35 ∧ 10 ≤ k) ∨ (d=55 ∧ 14 ≤ k) ∨
  (d=65 ∧ 16 ≤ k) ∨ (d=85 ∧ 20 ≤ k) ∨
  (d=77 ∧ 16 ≤ k) ∨ (d=91 ∧ 18 ≤ k)

/-- Every minimal block of the actual lifted relation lies in a coset,
with its *actual* support size constrained by the conductor. -/
theorem block_geometry (m : ℕ) (c : Fin m → ℤ) (h3 : ¬ 3 ∣ 2*m+1)
    (hb : weight c ≤ 10) (hz : Phase.freq (energy m) c = 0)
    (T : Finset (Fin (2*m+1))) (hT : T ⊆ support m c)
    (hm : MinimalZero (term m c) T) :
    ∃ d g r : ℕ, 2*m+1 = g*d ∧ r < g ∧ Shape d T.card ∧
      ∀ i ∈ T, i.val % g = r := by
  classical
  obtain ⟨d,g,r,E,hclass,hd,hnd,hr,hsq,hE,hEb,hEi,hw,hmZ,hred⟩ :=
    real_block_inventory m c h3 hb hz T hT hm
  have ha (i : Fin (2*m+1)) (hi : i ∈ T) : lift m c i ≠ 0 :=
    (mem_support m c i).mp (hT hi)
  have hmQ : MinimalZero (fun i => ((lift m c i : ℚ) : ℂ)*((root m)^g)^E i) T := by
    simpa only [Rat.cast_intCast,root] using hmZ
  have hpair (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
      (hpd : p ∣ d) (hqd : q ∣ d) : p+q ≤ T.card+2 :=
    PathUAM.CyclicBudget.pair_of_divisors d hsq hw T (fun i => (lift m c i : ℚ)) E
      hmQ hred p q hp hq hne hpd hqd
  have H : Shape d T.card := by
    unfold Shape
    rcases hclass with hp|h|h|h|h|h|h
    · left
      have hdiv : d ∣ 2*m+1 := ⟨g,by rw [hnd,mul_comm]⟩
      have hf : 5 ≤ d := by
        have ht := hp.two_le
        by_contra hlt
        have hc : d=2 ∨ d=3 ∨ d=4 := by omega
        rcases hc with rfl|rfl|rfl
        · obtain ⟨a,ha'⟩ := hdiv; omega
        · exact h3 hdiv
        · norm_num at hp
      exact ⟨hp,hf,(PathUAM.PureCycles.prime_block_full d hp hw T (lift m c) E hEb hEi ha hmZ).1⟩
    · right; left
      refine ⟨h,?_⟩
      have H := hpair 5 7 (by decide) (by decide) (by decide) (by rw [h]; decide) (by rw [h]; decide)
      omega
    · right; right; left
      refine ⟨h,?_⟩
      have H := hpair 5 11 (by decide) (by decide) (by decide) (by rw [h]; decide) (by rw [h]; decide)
      omega
    · right; right; right; left
      refine ⟨h,?_⟩
      have H := hpair 5 13 (by decide) (by decide) (by decide) (by rw [h]; decide) (by rw [h]; decide)
      omega
    · right; right; right; right; left
      refine ⟨h,?_⟩
      have H := hpair 5 17 (by decide) (by decide) (by decide) (by rw [h]; decide) (by rw [h]; decide)
      omega
    · right; right; right; right; right; left
      refine ⟨h,?_⟩
      have H := hpair 7 11 (by decide) (by decide) (by decide) (by rw [h]; decide) (by rw [h]; decide)
      omega
    · right; right; right; right; right; right
      refine ⟨h,?_⟩
      have H := hpair 7 13 (by decide) (by decide) (by decide) (by rw [h]; decide) (by rw [h]; decide)
      omega
  refine ⟨d,g,r,hnd,hr,H,?_⟩
  intro i hi
  rw [hE i hi]
  exact PathUAM.CosetGeometry.residue_of_normal g r (E i) hr

/-- Every point of a zero sum belongs to some minimal block contained
in that zero sum. The decomposition never splits coefficients. -/
theorem block_of_mem {I G : Type*} [DecidableEq I] [AddCommGroup G]
    (f : I → G) (S : Finset I) (h : (∑ i ∈ S, f i) = 0) :
    ∀ x ∈ S, ∃ T : Finset I, T ⊆ S ∧ x ∈ T ∧ MinimalZero f T := by
  classical
  have hd := decomposition_exists f S h
  clear h
  induction hd with
  | empty => intro x hx; simp at hx
  | leaf T hT => intro x hx; exact ⟨T,fun _ hi => hi,hx,hT⟩
  | join A B hab ha hb iha ihb =>
      intro x hx
      rcases Finset.mem_union.mp hx with hx|hx
      · obtain ⟨T,hT,hxT,hm⟩ := iha x hx
        exact ⟨T,fun i hi => Finset.mem_union.mpr (Or.inl (hT hi)),hxT,hm⟩
      · obtain ⟨T,hT,hxT,hm⟩ := ihb x hx
        exact ⟨T,fun i hi => Finset.mem_union.mpr (Or.inr (hT hi)),hxT,hm⟩

private theorem step_dvd (n g h d e : ℕ) (he : 0 < e)
    (hng : n=g*d) (hnh : n=h*e) (hd : e ∣ d) : g ∣ h := by
  obtain ⟨a,ha⟩ := hd
  have H : h*e = (g*a)*e := by rw [← hnh,hng,ha]; ring
  exact ⟨a,mul_right_cancel₀ (Nat.ne_of_gt he) H⟩

/-- A second disjoint block after a 35 block has conductor 5,7 or 35.
This is the root support budget, not an assumption about the partition. -/
theorem remainder35 (d k l : ℕ) (h : Shape d l) (hk : 10 ≤ k)
    (hb : k+l ≤ 20) : d=5 ∨ d=7 ∨ d=35 := by
  unfold Shape at h
  rcases h with ⟨hp,hp5,he⟩|⟨he,hl⟩|⟨he,hl⟩|⟨he,hl⟩|⟨he,hl⟩|⟨he,hl⟩|⟨he,hl⟩
  · have hcases : d=5 ∨ d=6 ∨ d=7 ∨ d=8 ∨ d=9 ∨ d=10 := by omega
    rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | decide | norm_num at hp
  · exact Or.inr (Or.inr he)
  all_goals omega

/-- With a central mixed conductor other than 35, a disjoint nonempty
remainder is possible only for the conductor 55, and is a 5-cycle. -/
theorem remainder_large (d e k l : ℕ) (hD : Shape d k) (hE : Shape e l)
    (hDmix : d=55 ∨ d=65 ∨ d=85 ∨ d=77 ∨ d=91) (hb : k+l ≤ 20) :
    d=55 ∧ e=5 := by
  have hn : ¬ d.Prime := by
    rcases hDmix with rfl|rfl|rfl|rfl|rfl <;> decide
  have h14 : 14 ≤ k := by
    unfold Shape at hD
    rcases hD with ⟨hp,_,_⟩|⟨he,hl⟩|⟨he,hl⟩|⟨he,hl⟩|⟨he,hl⟩|⟨he,hl⟩|⟨he,hl⟩
    · exact (hn hp).elim
    all_goals omega
  have hE5 : e=5 := by
    unfold Shape at hE
    rcases hE with ⟨hp,hp5,he⟩|⟨he,hl⟩|⟨he,hl⟩|⟨he,hl⟩|⟨he,hl⟩|⟨he,hl⟩|⟨he,hl⟩
    · have hc : e=5 ∨ e=6 := by omega
      rcases hc with rfl|rfl
      · rfl
      · norm_num at hp
    all_goals omega
  have hl5 : 5 ≤ l := by
    unfold Shape at hE
    rcases hE with ⟨hp,hp5,he⟩|⟨he,hl⟩|⟨he,hl⟩|⟨he,hl⟩|⟨he,hl⟩|⟨he,hl⟩|⟨he,hl⟩ <;> omega
  have hd55 : d=55 := by
    unfold Shape at hD
    rcases hD with ⟨hp,_,_⟩|⟨he,hl⟩|⟨he,hl⟩|⟨he,hl⟩|⟨he,hl⟩|⟨he,hl⟩|⟨he,hl⟩
    · exact (hn hp).elim
    all_goals omega
  exact ⟨hd55,hE5⟩

/-- Actual 35-block localization: all fibers of the full support modulo
its coset step have zero root evaluation. No particular partition need
be symmetric under reflection. -/
theorem localize35 (m : ℕ) (c : Fin m → ℤ) (h3 : ¬ 3 ∣ 2*m+1)
    (hb : weight c ≤ 10) (hz : Phase.freq (energy m) c = 0)
    (C : Finset (Fin (2*m+1))) (hC : C ⊆ support m c)
    (hm : MinimalZero (term m c) C)
    (g r : ℕ) (hng : 2*m+1=g*35) (hcard : 10 ≤ C.card)
    (hres : ∀ i ∈ C, i.val % g = r) (j : ℕ) :
    (∑ i ∈ support m c, if i.val % g = j then term m c i else 0) = 0 := by
  classical
  let S := support m c
  let R := S \ C
  have hS : (∑ i ∈ S, term m c i) = 0 := lift_relation m c hz
  have hR : (∑ i ∈ R, term m c i) = 0 := zero_complement (term m c) S C hC hS hm.2.1
  have hsize : S.card ≤ 20 := by
    have hle : S.card ≤ ∑ i ∈ S, (lift m c i).natAbs := by
      rw [Finset.card_eq_sum_ones]
      apply Finset.sum_le_sum
      intro i hi
      have H := (mem_support m c i).mp hi
      omega
    rw [lift_weight] at hle
    omega
  have hmono : ∀ T : Finset (Fin (2*m+1)), T ⊆ R → MinimalZero (term m c) T →
      ∃ a : ℕ, ∀ i ∈ T, i.val % g = a := by
    intro T hT ht
    have hTS : T ⊆ S := fun i hi => (Finset.mem_sdiff.mp (hT hi)).1
    have hCT : Disjoint C T := by
      rw [Finset.disjoint_left]
      intro i hi hit
      exact (Finset.mem_sdiff.mp (hT hit)).2 hi
    have hU : C ∪ T ⊆ S := by
      intro i hi
      rcases Finset.mem_union.mp hi with hi|hi
      · exact hC hi
      · exact hTS hi
    have hct := Finset.card_le_card hU
    rw [Finset.card_union_of_disjoint hCT] at hct
    obtain ⟨d,h,a,hnh,ha,hshape,hTa⟩ := block_geometry m c h3 hb hz T hTS ht
    have hcases := remainder35 d C.card T.card hshape hcard (hct.trans hsize)
    have hd : d ∣ 35 := by rcases hcases with rfl|rfl|rfl <;> decide
    have hdpos : 0 < d := by rcases hcases with rfl|rfl|rfl <;> decide
    have hgh : g ∣ h := step_dvd (2*m+1) g h 35 d hdpos hng hnh hd
    exact ⟨a % g,PathUAM.CosetGeometry.residue_coarsens T (fun i => i.val) h g a hgh hTa⟩
  have hr := zero_sum_localizes (term m c) (fun i => i.val % g) R hR hmono j
  have hc : (∑ i ∈ C, if i.val % g = j then term m c i else 0) = 0 :=
    zero_sum_localizes (term m c) (fun i => i.val % g) C hm.2.1
      (fun T hT _ => ⟨r,fun i hi => hres i (hT hi)⟩) j
  have hd : Disjoint R C := Finset.sdiff_disjoint
  have hu : R ∪ C = S := Finset.sdiff_union_of_subset hC
  change (∑ i ∈ S, if i.val % g = j then term m c i else 0) = 0
  rw [← hu,Finset.sum_union hd,hr,hc,add_zero]

/-- For the other mixed conductors a large block forces the entire
relation to lie in the *central* subgroup of that conductor. -/
theorem localize_large (m : ℕ) (c : Fin m → ℤ) (h3 : ¬ 3 ∣ 2*m+1)
    (hb : weight c ≤ 10) (hz : Phase.freq (energy m) c = 0)
    (C : Finset (Fin (2*m+1))) (hC : C ⊆ support m c)
    (hm : MinimalZero (term m c) C)
    (d g r : ℕ) (hng : 2*m+1=g*d) (hr : r<g)
    (hshape : Shape d C.card) (hmix : d=55 ∨ d=65 ∨ d=85 ∨ d=77 ∨ d=91)
    (hres : ∀ i ∈ C, i.val % g = r) :
    r=0 ∧ ∀ i ∈ support m c, i.val % g = 0 := by
  classical
  let S := support m c
  let R := S \ C
  have hn : ¬ d.Prime := by rcases hmix with rfl|rfl|rfl|rfl|rfl <;> decide
  have h14 : 14 ≤ C.card := by
    unfold Shape at hshape
    rcases hshape with ⟨hp,_,_⟩|⟨he,hl⟩|⟨he,hl⟩|⟨he,hl⟩|⟨he,hl⟩|⟨he,hl⟩|⟨he,hl⟩
    · exact (hn hp).elim
    all_goals omega
  have hS : (∑ i ∈ S, term m c i) = 0 := lift_relation m c hz
  have hR : (∑ i ∈ R, term m c i) = 0 := zero_complement (term m c) S C hC hS hm.2.1
  have hsize : S.card ≤ 20 := by
    have hle : S.card ≤ ∑ i ∈ S, (lift m c i).natAbs := by
      rw [Finset.card_eq_sum_ones]
      apply Finset.sum_le_sum
      intro i hi
      have H := (mem_support m c i).mp hi
      omega
    rw [lift_weight] at hle
    omega
  let τ := reflect (2*m+1)
  have hinv : Function.Involutive τ := by
    intro i
    by_cases h0 : i.val=0
    · have hi : i=0 := Fin.ext h0
      subst i
      have hτ : τ 0 = 0 := by apply Fin.ext; simp [τ,reflect]
      rw [hτ,hτ]
    · obtain ⟨⟨j,b⟩,rfl⟩ := idx_surj_nonzero m i h0
      change reflect (2*m+1) (reflect (2*m+1) (idx m (j,b))) = _
      rw [reflect_idx,reflect_idx]
      cases b <;> rfl
  have hclose : ∀ i ∈ S, τ i ∈ S := by
    intro i hi
    apply (mem_support m c _).mpr
    change lift m c (reflect (2*m+1) i) ≠ 0
    rw [lift_even]
    exact (mem_support m c i).mp hi
  have href : ∀ i ∈ S, i.val+(τ i).val=2*m+1 := by
    intro i hi
    have hnz : i.val ≠ 0 := by
      intro h0
      have he : i=0 := Fin.ext h0
      exact (mem_support m c i).mp hi (by rw [he,lift_zero])
    have hlt := i.isLt
    change i.val+(2*m+1-i.val)%(2*m+1)=2*m+1
    rw [Nat.mod_eq_of_lt (show 2*m+1-i.val<2*m+1 by omega)]
    omega
  have hr0 := PathUAM.CosetGeometry.large_block_central S C (fun i => i.val) τ
    (2*m+1) g d r (by omega) hng hr hinv hclose href hC hres hsize (by omega)
  have hcentral : ∀ i ∈ C, i.val % g = 0 := by
    intro i hi
    rw [hres i hi,hr0]
  refine ⟨hr0,?_⟩
  intro i hi
  by_cases hic : i ∈ C
  · exact hcentral i hic
  have hir : i ∈ R := Finset.mem_sdiff.mpr ⟨hi,hic⟩
  obtain ⟨T,hT,hiT,hmT⟩ := block_of_mem (term m c) R hR i hir
  have hTS : T ⊆ S := fun j hj => (Finset.mem_sdiff.mp (hT hj)).1
  have hCT : Disjoint C T := by
    rw [Finset.disjoint_left]
    intro j hj hjT
    exact (Finset.mem_sdiff.mp (hT hjT)).2 hj
  have hU : C ∪ T ⊆ S := by
    intro j hj
    rcases Finset.mem_union.mp hj with hj|hj
    · exact hC hj
    · exact hTS hj
  have hct := Finset.card_le_card hU
  rw [Finset.card_union_of_disjoint hCT] at hct
  obtain ⟨e,h,a,hnh,ha,hsh,hTa⟩ := block_geometry m c h3 hb hz T hTS hmT
  obtain ⟨hd,he⟩ := remainder_large d e C.card T.card hshape hsh hmix (hct.trans hsize)
  have hgh : g ∣ h := step_dvd (2*m+1) g h d e (by omega) hng hnh (by rw [hd,he]; decide)
  have hTa' := PathUAM.CosetGeometry.residue_coarsens T (fun j => j.val) h g a hgh hTa
  have hsmall : 5 ≤ T.card := by
    unfold Shape at hsh
    rcases hsh with ⟨hp,hp5,hek⟩|⟨hek,hl⟩|⟨hek,hl⟩|⟨hek,hl⟩|⟨hek,hl⟩|⟨hek,hl⟩|⟨hek,hl⟩ <;> omega
  have hg : 0 < g := by omega
  have ha0 : a%g = 0 := by
    by_contra hn0
    exact PathUAM.CosetGeometry.noncentral_remainder_impossible S C T (fun j => j.val) τ
      (2*m+1) g d (a%g) (by omega) hng (Nat.mod_lt _ hg) hn0 hinv hclose href
      hC hTS hcentral hTa' hsize h14 hsmall
  rw [hTa' i hiT,ha0]

#print axioms block_geometry
#print axioms block_of_mem
#print axioms remainder35
#print axioms remainder_large
#print axioms localize35
#print axioms localize_large
end PathUAM.BlockLocalization
