import PathUAM.PathZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZComponentDecomposition

/-! DP I §3.4: a center-supported ambient relation is exactly a
zero-extended smaller spectral vector. The center-35 classification and
its counting bounds are transported directly, without reclassifying axes. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.Central35Dilate
open OddMoments FreeMoments OddSupport TargetCounts ClassCosts Central35Shapes

/-- Multiplication of positive spectral indices by the conductor quotient. -/
def index (m k g : ℕ) (hn : 2*m+1=g*(2*k+1)) (hg : 0<g)
    (i : Fin k) : Fin m :=
  ⟨g*(i.val+1)-1, by
    have h := Nat.mul_le_mul_left g (Nat.succ_le_of_lt i.isLt)
    have hp : 0 < g*(i.val+1) := Nat.mul_pos hg (Nat.succ_pos i.val)
    have he : g*(2*k+1) = 2*(g*k)+g := by ring
    rw [he] at hn
    have hk : g*k ≤ m := by omega
    exact (Nat.sub_lt hp (by decide : 0 < 1)).trans_le (h.trans hk)⟩

theorem index_value (m k g : ℕ) (hn : 2*m+1=g*(2*k+1)) (hg : 0<g)
    (i : Fin k) : (index m k g hn hg i).val+1=g*(i.val+1) := by
  change g*(i.val+1)-1+1=g*(i.val+1)
  have hp : 0 < g*(i.val+1) := Nat.mul_pos hg (Nat.succ_pos i.val)
  exact Nat.sub_add_cancel (Nat.succ_le_of_lt hp)

theorem index_injective (m k g : ℕ) (hn : 2*m+1=g*(2*k+1)) (hg : 0<g) :
    Function.Injective (index m k g hn hg) := by
  intro i j h
  have he := congrArg (fun x : Fin m => x.val+1) h
  rw [index_value,index_value] at he
  have h' := Nat.eq_of_mul_eq_mul_left hg he
  apply Fin.ext
  change i.val = j.val
  omega

/-- The image is precisely the ambient positive indices divisible by g. -/
theorem image_iff (m k g : ℕ) (hn : 2*m+1=g*(2*k+1)) (hg : 0<g) (j : Fin m) :
    j ∈ (Finset.univ : Finset (Fin k)).image (index m k g hn hg) ↔ g ∣ j.val+1 := by
  constructor
  · intro hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact ⟨i.val+1,index_value m k g hn hg i⟩
  · rintro ⟨l,hl⟩
    have hlp : 0<l := by
      by_contra! h
      have h0 : l=0 := by omega
      simp [h0] at hl
    have hle : l≤k := by
      by_contra! h
      have hmul := Nat.mul_le_mul_left g (show k+1≤l by omega)
      have he : g*(2*k+1)=2*(g*k)+g := by ring
      rw [Nat.mul_add,Nat.mul_one,← hl] at hmul
      omega
    let i : Fin k := ⟨l-1,by omega⟩
    refine Finset.mem_image.mpr ⟨i,Finset.mem_univ _,Fin.ext ?_⟩
    have he := index_value m k g hn hg i
    have hi : i.val+1=l := by dsimp [i]; omega
    rw [hi,← hl] at he
    omega

def restrict (m k g : ℕ) (hn : 2*m+1=g*(2*k+1)) (hg : 0<g)
    (c : Fin m → ℤ) : Fin k → ℤ := fun i => c (index m k g hn hg i)

def Central (m g : ℕ) (c : Fin m → ℤ) : Prop :=
  ∀ j, ¬ g ∣ j.val+1 → c j=0

theorem restrict_injective (m k g : ℕ) (hn : 2*m+1=g*(2*k+1)) (hg : 0<g)
    (c d : Fin m → ℤ) (hc : Central m g c) (hd : Central m g d)
    (h : restrict m k g hn hg c=restrict m k g hn hg d) : c=d := by
  funext j
  by_cases hj : g ∣ j.val+1
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ((image_iff m k g hn hg j).mpr hj)
    exact congrFun h i
  · rw [hc j hj,hd j hj]

/-- Sums of all zero-preserving statistics are identical. -/
theorem sum_restrict {G : Type*} [AddCommMonoid G] (m k g : ℕ)
    (hn : 2*m+1=g*(2*k+1)) (hg : 0<g) (c : Fin m → ℤ) (hc : Central m g c)
    (f : Fin m → ℤ → G) (hf : ∀ j, f j 0=0) :
    (∑ j : Fin m, f j (c j)) = ∑ i : Fin k, f (index m k g hn hg i) (restrict m k g hn hg c i) := by
  classical
  let S := (Finset.univ : Finset (Fin k)).image (index m k g hn hg)
  calc
    _ = ∑ j ∈ S, f j (c j) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro j _ hj
      have hz : c j=0 := hc j (fun h => hj ((image_iff m k g hn hg j).mpr h))
      rw [hz,hf]
    _ = _ := by
      unfold S
      rw [Finset.sum_image (fun _ _ _ _ h => index_injective m k g hn hg h)] <;> rfl

/-- The energies agree exactly, not merely up to a common factor. -/
theorem energy_index (m k g : ℕ) (hn : 2*m+1=g*(2*k+1)) (hg : 0<g) (i : Fin k) :
    energy m (index m k g hn hg i) = energy k i := by
  have hnR : (2:ℝ)*(m:ℝ)+1=(g:ℝ)*(2*(k:ℝ)+1) := by exact_mod_cast hn
  have hi : ((index m k g hn hg i).val:ℝ)+1=(g:ℝ)*((i.val:ℝ)+1) := by
    exact_mod_cast index_value m k g hn hg i
  have hgR : (g:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hg)
  have hkR : 2*(k:ℝ)+1≠0 := by positivity
  have harg : (2*Real.pi/((g:ℝ)*(2*(k:ℝ)+1)))*((g:ℝ)*((i.val:ℝ)+1)) =
      (2*Real.pi/(2*(k:ℝ)+1))*((i.val:ℝ)+1) := by
    field_simp [hgR,hkR] <;> ring
  unfold energy
  rw [hnR,hi,harg]

theorem freq_restrict (m k g : ℕ) (hn : 2*m+1=g*(2*k+1)) (hg : 0<g)
    (c : Fin m → ℤ) (hc : Central m g c) :
    Phase.freq (energy m) c=Phase.freq (energy k) (restrict m k g hn hg c) := by
  unfold Phase.freq
  rw [sum_restrict m k g hn hg c hc (fun j z => (z:ℝ)*energy m j) (by intro j; simp)]
  simp_rw [energy_index m k g hn hg]

/-- Statistics needed by the exact error-cost estimates. -/
theorem statistics (m k g : ℕ) (hn : 2*m+1=g*(2*k+1)) (hg : 0<g)
    (c : Fin m → ℤ) (hc : Central m g c) :
    let v := restrict m k g hn hg c
    weight c=weight v ∧ charge c=charge v ∧
    (positive c).card=(positive v).card ∧ (negative c).card=(negative v).card ∧
    (doubled c).card=(doubled v).card := by
  let v := restrict m k g hn hg c
  have hs (F : ℤ → ℕ) (hF : F 0=0) : (∑ j : Fin m, F (c j))=∑ i : Fin k, F (v i) :=
    sum_restrict m k g hn hg c hc (fun _ => F) (fun _ => hF)
  have hw : weight c=weight v := hs Int.natAbs (by decide)
  have hq : charge c=charge v := sum_restrict m k g hn hg c hc (fun _ z => z) (fun _ => rfl)
  have hp := hs (fun z => if 0<z then 1 else 0) (by decide)
  have hneg := hs (fun z => if z<0 then 1 else 0) (by decide)
  have hd := hs (fun z => if 2≤z then 1 else 0) (by decide)
  refine ⟨hw,hq,?_,?_,?_⟩
  · simp only [positive,Finset.card_eq_sum_ones,Finset.sum_filter]
    exact hp
  · simp only [negative,Finset.card_eq_sum_ones,Finset.sum_filter]
    exact hneg
  · simp only [doubled,Finset.card_eq_sum_ones,Finset.sum_filter]
    exact hd

/-- The existing q=35 cover applies to every central 35-component in an
arbitrary ambient modulus. It also preserves the hypotheses for cost bounds. -/
theorem central35_cover (m g : ℕ) (hn : 2*m+1=g*35) (hg : 0<g)
    (c : Fin m → ℤ) (hc : Central m g c) (hw : 0<weight c)
    (hr : Relevant c) (hz : Phase.freq (energy m) c=0) :
    let v := restrict m 17 g hn hg c
    (v ∈ pureVectors ∧ ShapeI c) ∨ (v ∈ fiveVectors ∧ ShapeII c) ∨
      (v ∈ doubleVectors ∧ ShapeVI c) := by
  let v := restrict m 17 g hn hg c
  obtain ⟨hW,hQ,hP,hN,hD⟩ := statistics m 17 g hn hg c hc
  change weight c=weight v at hW
  change charge c=charge v at hQ
  have hvR : Relevant v := by
    simpa only [Relevant,← hW,← hQ] using hr
  have hvZ : Phase.freq (energy 17) v=0 := (freq_restrict m 17 g hn hg c hc).symm.trans hz
  have hpos : 0<weight v := hW ▸ hw
  have hv := central_cover v hpos hvR hvZ
  rcases Finset.mem_union.mp hv with h|h
  · rcases Finset.mem_union.mp h with h|h
    · left
      refine ⟨h,?_⟩
      rw [ShapeI,hW,hQ,hP,hN]
      exact pure_vector_shape v h
    · right; left
      refine ⟨h,?_⟩
      rw [ShapeII,hW,hQ,hP,hD]
      exact five_vector_shape v h
  · right; right
    refine ⟨h,?_⟩
    rw [ShapeVI,hW,hQ,hP,hD]
    exact double_vector_shape v h

/-- Any central family with restrictions in a finite catalogue injects
into that catalogue; in particular Types V and VI cost at most 6 and 1. -/
theorem catalogue_count (m g : ℕ) (hn : 2*m+1=g*35) (hg : 0<g)
    (S : Finset (Fin m → ℤ)) (T : Finset Q35.Vec)
    (hc : ∀ c ∈ S, Central m g c) (ht : ∀ c ∈ S, restrict m 17 g hn hg c ∈ T) :
    S.card≤T.card := by
  apply Finset.card_le_card_of_injOn (restrict m 17 g hn hg)
  · exact ht
  · intro c hc' d hd' h
    exact restrict_injective m 17 g hn hg c d (hc c hc') (hc d hd') h

theorem central35_counts (m g : ℕ) (hn : 2*m+1=g*35) (hg : 0<g)
    (S T : Finset (Fin m → ℤ))
    (hs : ∀ c ∈ S, Central m g c ∧ restrict m 17 g hn hg c ∈ fiveVectors)
    (ht : ∀ c ∈ T, Central m g c ∧ restrict m 17 g hn hg c ∈ doubleVectors) :
    S.card≤6 ∧ T.card≤1 := by
  obtain ⟨_,h5,h6⟩ := vector_counts
  exact ⟨(catalogue_count m g hn hg S fiveVectors (fun c h => (hs c h).1) (fun c h => (hs c h).2)).trans h5,
    (catalogue_count m g hn hg T doubleVectors (fun c h => (ht c h).1) (fun c h => (ht c h).2)).trans h6⟩

/-- The central folded component really has its positive indices in the
multiples of the quotient. -/
theorem zero_component_central (m g : ℕ) (hg : 0<g) (c : Fin m → ℤ) :
    Central m g (ComponentDecomposition.component m g 0 c) := by
  intro j hj
  have hr := Nat.mod_lt (j.val+1) hg
  have hnz : (j.val+1)%g ≠ 0 := fun h => hj (Nat.dvd_of_mod_eq_zero h)
  have hf : ComponentDecomposition.fold g (j.val+1) ≠ 0 := by
    unfold ComponentDecomposition.fold
    by_cases h : (j.val+1)%g ≤ g-(j.val+1)%g
    · rw [min_eq_left h]; exact hnz
    · rw [min_eq_right (by omega)]; omega
  change (if ComponentDecomposition.fold g (j.val+1)=0 then c j else 0)=0
  exact if_neg hf

/-- The center-supported weight-five component has the actual eight-axis
short classification. In particular the charge alternatives ±1, ±5
are transported without an additional central-array hypothesis. -/
theorem central35_short (m g : ℕ) (hn : 2*m+1=g*35) (hg : 0<g)
    (c : Fin m → ℤ) (hc : Central m g c) (hw : 0<weight c) (hb : weight c≤5)
    (hz : Phase.freq (energy m) c=0) :
    weight c=5 ∧ (charge c=1 ∨ charge c= -1 ∨ charge c=5 ∨ charge c= -5) ∧
    ∃ a b d e f : ℤ, (a,b,d,e,f) ∈ Component35Short.shortFive ∧
      restrict m 17 g hn hg c=Q35.lattice a b d e f := by
  let v := restrict m 17 g hn hg c
  obtain ⟨hW,hQ,_,_,_⟩ := statistics m 17 g hn hg c hc
  change weight c=weight v at hW
  change charge c=charge v at hQ
  have hv : Phase.freq (energy 17) v=0 := (freq_restrict m 17 g hn hg c hc).symm.trans hz
  obtain ⟨a,b,d,e,f,hvE⟩ := (Q35.kernel v).mp hv
  rw [hvE,Q35.weight_eq] at hW
  obtain ⟨hs,hm,hq⟩ := Component35Short.central_short a b d e f (by omega) (by omega)
  have hq' : charge v=7*(a+b)+5*(d+e+f) := by
    rw [hvE]
    exact Q35.charge_eq a b d e f
  rw [hq'] at hQ
  refine ⟨by omega,?_,a,b,d,e,f,hm,hvE⟩
  rw [hQ]
  exact hq

end PathUAM.Central35Dilate

#print axioms PathUAM.Central35Dilate.index_value
#print axioms PathUAM.Central35Dilate.index_injective
#print axioms PathUAM.Central35Dilate.image_iff
#print axioms PathUAM.Central35Dilate.restrict_injective
#print axioms PathUAM.Central35Dilate.sum_restrict
#print axioms PathUAM.Central35Dilate.energy_index
#print axioms PathUAM.Central35Dilate.freq_restrict
#print axioms PathUAM.Central35Dilate.statistics
#print axioms PathUAM.Central35Dilate.central35_cover
#print axioms PathUAM.Central35Dilate.catalogue_count
#print axioms PathUAM.Central35Dilate.central35_counts
#print axioms PathUAM.Central35Dilate.zero_component_central
#print axioms PathUAM.Central35Dilate.central35_short
