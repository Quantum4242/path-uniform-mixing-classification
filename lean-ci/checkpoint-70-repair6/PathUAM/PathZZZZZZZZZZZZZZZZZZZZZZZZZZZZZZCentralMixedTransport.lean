import PathUAM.PathZZZZZZZZZZZZZZZZZZZZZZZZZZZZZCentralHalfTransport
import PathUAM.PathZZZZZZZZZZZZZZZZZClassCosts

/-! Part I §3.3: apply the local central classification to actual localized
spectral vectors. The counting reduction below retains the half-axis values,
so it can later bound distinct ambient vectors, not just possible shapes. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.CentralMixedTransport
open OddCyclicLift Conductor385Closure CosetArrayTransport CentralHalfTransport

local instance (n : ℕ) : NeZero (2*n+1) := ⟨by omega⟩

def halfStat {r s : ℕ} (a : Fin r → ℤ) (b : Fin s → ℤ) (F : ℤ → ℤ) : ℤ :=
  (∑ i, F (a i)) + (∑ j, F (b j)) + 2*(∑ i, ∑ j, F (a i+b j))

/-- Once the actual relation is localized to the central two-prime subgroup,
its normalized axes and all zero-preserving statistics are obtained without
postulating an additive array. -/
theorem actual_half_data (m r s g : ℕ) (c : Fin m → ℤ)
    (hn : 2*m+1=g*((2*r+1)*(2*s+1))) (hg : 0<g)
    (hp : (2*r+1).Prime) (hq : (2*s+1).Prime) (hc : (2*r+1).Coprime (2*s+1))
    (hw : IsPrimitiveRoot ((BlockLocalization.root m)^g) ((2*r+1)*(2*s+1)))
    (hs : ∀ j ∈ support m c, j.val%g=0)
    (hz : Phase.freq (OddMoments.energy m) c = 0) :
    let D := fun i j => lift m c (embed (2*m+1) g ((2*r+1)*(2*s+1)) 0 hn hg
      (ResidueCoordinates.index (2*r+1) (2*s+1) (i,j)))
    ∃ a : Fin r → ℤ, ∃ b : Fin s → ℤ,
      (∀ i, a i = D (idx r (i,false)) 0) ∧
      (∀ j, b j = D 0 (idx s (j,false))) ∧
      (∀ F : ℤ → ℤ, F 0=0 → (∑ i, F (c i)) = halfStat a b F) := by
  let D := fun i j => lift m c (embed (2*m+1) g ((2*r+1)*(2*s+1)) 0 hn hg
      (ResidueCoordinates.index (2*r+1) (2*s+1) (i,j)))
  have hzero : (∑ j ∈ support m c, if j.val%g=0 then BlockLocalization.term m c j else 0)=0 := by
    calc
      _ = ∑ j ∈ support m c, BlockLocalization.term m c j := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [if_pos (hs j hj)]
      _ = 0 := lift_relation m c hz
  have hadd : ∃ a : Fin (2*r+1) → ℤ, ∃ b : Fin (2*s+1) → ℤ,
      ∀ i j, D i j=a i+b j :=
    additive_coset m c g (2*r+1) (2*s+1) 0 hp hq hc hn hg hw hzero
  obtain ⟨h00,ha,hb⟩ := actual_axes m r s g c hn hg
  have hnorm := normalized_axes D h00 hadd
  refine ⟨fun i => D (idx r (i,false)) 0,fun j => D 0 (idx s (j,false)),
    fun _ => rfl,fun _ => rfl,?_⟩
  intro F hF
  exact central_statistic m r s g c hn hg hc hs (fun i => D i 0) (fun j => D 0 j)
    h00 h00 ha hb hnorm F hF

/-- A half-axis of full support with values in {0,A} is constant. -/
theorem full_axis {r : ℕ} (a : Fin r → ℤ) (A : ℤ)
    (ha : ∀ i, a i=0 ∨ a i=A) (hcard : (CentralMixed.active a).card=r) :
    ∀ i, a i=A := by
  classical
  have hu : CentralMixed.active a = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [hcard]
  intro i
  have hi : i ∈ CentralMixed.active a := by rw [hu]; exact Finset.mem_univ _
  have hn : a i ≠ 0 := (Finset.mem_filter.mp hi).2
  exact (ha i).resolve_left hn

/-- Sum any integer-valued statistic on a two-value axis. -/
theorem two_value_sum {s : ℕ} (b : Fin s → ℤ) (B : ℤ)
    (hb : ∀ j, b j=0 ∨ b j=B) (hB : B ≠ 0) (F : ℤ → ℤ) :
    (∑ j, F (b j)) = (s:ℤ)*F 0 + ((CentralMixed.active b).card:ℤ)*(F B-F 0) := by
  classical
  calc
    _ = ∑ j, (F 0 + if b j ≠ 0 then F B-F 0 else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      rcases hb j with h|h <;> simp [h,hB] <;> ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp [CentralMixed.active,Finset.sum_const,nsmul_eq_mul] <;> ring

/-- Both permitted central mixed patterns have a completely occupied first
axis; the second axis's active count determines every statistic. -/
theorem full_first_stat {r s : ℕ} (a : Fin r → ℤ) (b : Fin s → ℤ) (A : ℤ)
    (hA : A ≠ 0) (ha : ∀ i, a i=A) (hb : ∀ j, b j=0 ∨ b j= -A)
    (F : ℤ → ℤ) (hF : F 0=0) :
    halfStat a b F = (r:ℤ)*F A + ((CentralMixed.active b).card:ℤ)*F (-A) +
      2*(r:ℤ)*((s:ℤ)-((CentralMixed.active b).card:ℤ))*F A := by
  have h1 := two_value_sum b (-A) hb (neg_ne_zero.mpr hA) F
  have h2 := two_value_sum b (-A) hb (neg_ne_zero.mpr hA) (fun z => F (A+z))
  simp only [hF,zero_mul,zero_add,sub_zero] at h1
  simp only [add_zero,add_neg_cancel,hF,zero_sub] at h2
  unfold halfStat
  simp only [ha, h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Translate the half-axis classification into the exact signs/multiplicity
statistics used by the correction bound. The both-active condition is
explicit: the pure-axis and 35-coset branches are not handled here. -/
theorem classified_statistics {m r s : ℕ} (c : Fin m → ℤ)
    (a : Fin r → ℤ) (b : Fin s → ℤ)
    (hstat : ∀ F : ℤ → ℤ, F 0=0 → (∑ i, F (c i)) = halfStat a b F)
    (hC : CentralMixed.Conductors r s)
    (ha : 1 ≤ (CentralMixed.active a).card) (hb : 1 ≤ (CentralMixed.active b).card)
    (hL : CentralMixed.weight a b ≤ 10) (hEven : CentralMixed.weight a b % 2=0)
    (hQ : CentralMixed.charge a b=2 ∨ CentralMixed.charge a b=0) :
    (r=3 ∧ s=5 ∧ (∀ F : ℤ → ℤ, F 0=0 → (∑ i, F (c i)) = 3*F (-1)+5*F 1)) ∨
    (r=2 ∧ s=5 ∧ (∀ F : ℤ → ℤ, F 0=0 → (∑ i, F (c i)) = 6*F 1+4*F (-1))) := by
  obtain ⟨A,haA,hbA,hcases⟩ := CentralMixed.classify a b hC ha hb hL hEven hQ
  rcases hcases with h|h
  · obtain ⟨hr,hs,hu,hv,hA,_,_⟩ := h
    have hfull := full_axis a A haA (hu.trans hr.symm)
    refine Or.inl ⟨hr,hs,?_⟩
    intro F hF
    rw [hstat F hF,full_first_stat a b A (by omega) hfull hbA F hF,hv,hA,hr,hs] <;> norm_num
  · obtain ⟨hr,hs,hu,hv,hA,_,_⟩ := h
    have hfull := full_axis a A haA (hu.trans hr.symm)
    refine Or.inr ⟨hr,hs,?_⟩
    intro F hF
    rw [hstat F hF,full_first_stat a b A (by omega) hfull hbA F hF,hv,hA,hr,hs] <;> ring

private theorem cast_weight {m : ℕ} (c : Fin m → ℤ) :
    (OddMoments.weight c : ℤ) = ∑ i, |c i| := by
  unfold OddMoments.weight
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : 0 ≤ c i
  · rw [abs_of_nonneg h]
    exact Int.natAbs_of_nonneg h
  · have hn : c i ≤ 0 := by omega
    rw [abs_of_nonpos hn]
    exact Int.ofNat_natAbs_of_nonpos hn

private theorem half_charge {r s : ℕ} (a : Fin r → ℤ) (b : Fin s → ℤ) :
    halfStat a b id = CentralMixed.charge a b := by
  unfold halfStat CentralMixed.charge
  simp only [id_eq,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,← Finset.sum_mul,← Finset.mul_sum]
  ring

/-- The actual spectral relevance condition supplies all three arithmetic
hypotheses of the central classification. -/
theorem relevant_classified {m r s : ℕ} (c : Fin m → ℤ)
    (a : Fin r → ℤ) (b : Fin s → ℤ)
    (hstat : ∀ F : ℤ → ℤ, F 0=0 → (∑ i, F (c i)) = halfStat a b F)
    (hC : CentralMixed.Conductors r s)
    (ha : 1 ≤ (CentralMixed.active a).card) (hb : 1 ≤ (CentralMixed.active b).card)
    (hrel : OddSupport.Relevant c) :
    (r=3 ∧ s=5 ∧ (∀ F : ℤ → ℤ, F 0=0 → (∑ i, F (c i)) = 3*F (-1)+5*F 1)) ∨
    (r=2 ∧ s=5 ∧ (∀ F : ℤ → ℤ, F 0=0 → (∑ i, F (c i)) = 6*F 1+4*F (-1))) := by
  have hweight : (OddMoments.weight c : ℤ) = CentralMixed.weight a b := by
    rw [cast_weight c]
    exact hstat (fun z => |z|) (by norm_num)
  have hcharge : FreeMoments.charge c = CentralMixed.charge a b := by
    unfold FreeMoments.charge
    exact (hstat id rfl).trans (half_charge a b)
  obtain ⟨hL,hE,hQ⟩ := hrel
  have hL' : CentralMixed.weight a b ≤ 10 := by omega
  have hE' : CentralMixed.weight a b % 2=0 := by omega
  have hQ' : CentralMixed.charge a b=2 ∨ CentralMixed.charge a b=0 := by omega
  exact classified_statistics c a b hstat hC ha hb hL' hE' hQ'

/-- Convert the all-statistics equality into the exact coefficient shape
hypotheses of the error-budget theorem. -/
theorem shapes_of_statistics {m : ℕ} (c : Fin m → ℤ)
    (h : (∀ F : ℤ → ℤ, F 0=0 → (∑ i, F (c i)) = 3*F (-1)+5*F 1) ∨
         (∀ F : ℤ → ℤ, F 0=0 → (∑ i, F (c i)) = 6*F 1+4*F (-1))) :
    ClassCosts.ShapeII c ∨ ClassCosts.ShapeIII c := by
  have pos : ((TargetCounts.positive c).card : ℤ) = ∑ i, if 0<c i then 1 else 0 := by
    rw [TargetCounts.positive,Finset.card_eq_sum_ones,Nat.cast_sum,Finset.sum_filter]
    simp
  have dbl : ((TargetCounts.doubled c).card : ℤ) = ∑ i, if 2≤c i then 1 else 0 := by
    rw [TargetCounts.doubled,Finset.card_eq_sum_ones,Nat.cast_sum,Finset.sum_filter]
    simp
  rcases h with h|h
  · have hw := (cast_weight c).trans (h (fun z => |z|) (by norm_num))
    have hq := h id rfl
    have hp := pos.trans (h (fun z => if 0<z then 1 else 0) (by norm_num))
    have hd := dbl.trans (h (fun z => if 2≤z then 1 else 0) (by norm_num))
    have hd0 : (TargetCounts.doubled c).card = 0 := by
      have hdz : ((TargetCounts.doubled c).card : ℤ) = 0 := hd.trans (by norm_num)
      exact_mod_cast hdz
    norm_num at hw hq hp
    left
    unfold ClassCosts.ShapeII FreeMoments.charge
    exact ⟨by omega,by simpa using hq,by omega,hd0⟩
  · have hw := (cast_weight c).trans (h (fun z => |z|) (by norm_num))
    have hq := h id rfl
    have hp := pos.trans (h (fun z => if 0<z then 1 else 0) (by norm_num))
    have hd := dbl.trans (h (fun z => if 2≤z then 1 else 0) (by norm_num))
    have hd0 : (TargetCounts.doubled c).card = 0 := by
      have hdz : ((TargetCounts.doubled c).card : ℤ) = 0 := hd.trans (by norm_num)
      exact_mod_cast hdz
    norm_num at hw hq hp
    right
    unfold ClassCosts.ShapeIII FreeMoments.charge
    exact ⟨by omega,by simpa using hq,by omega,hd0⟩

#print axioms actual_half_data
#print axioms full_axis
#print axioms two_value_sum
#print axioms full_first_stat
#print axioms classified_statistics
#print axioms relevant_classified
#print axioms shapes_of_statistics
end PathUAM.CentralMixedTransport
