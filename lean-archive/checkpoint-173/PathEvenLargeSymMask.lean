import PathUAM.PathEvenLargeSymTransport

/-! DP III §4.3. Selected reduced blocks force both symmetric axes
to be active. Recover the entire CRT array from its two finite masks
and a single sign. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenLargeMixedCount
open Conductor385Closure Localization
local instance (n : ℕ) : NeZero (2*n+1) := ⟨by omega⟩
local instance (r s : ℕ) : NeZero ((2*r+1)*(2*s+1)) :=
  ⟨Nat.mul_ne_zero (by omega) (by omega)⟩

theorem sym_axis_ext (n : ℕ) (a b : Fin (2*n+1) → ℤ)
    (ha0 : a 0=b 0)
    (ha : ∀ i, a (reflect (2*n+1) i)=a i)
    (hb : ∀ i, b (reflect (2*n+1) i)=b i)
    (hh : ∀ i, a (OddCyclicLift.idx n (i,false))=b (OddCyclicLift.idx n (i,false))) :
    a=b := by
  funext j
  by_cases hj : j.val=0
  · have he : j=0 := Fin.ext hj
    rw [he,ha0]
  · obtain ⟨⟨i,d⟩,he⟩ := OddCyclicLift.idx_surj_nonzero n j hj
    rw [← he]
    cases d
    · exact hh i
    · have H := ha (OddCyclicLift.idx n (i,false))
      have H' := hb (OddCyclicLift.idx n (i,false))
      rw [OddCyclicLift.reflect_idx] at H H'
      exact H.trans ((hh i).trans H'.symm)

theorem sym_axis_zero (n : ℕ) (a : Fin (2*n+1) → ℤ)
    (h0 : a 0=0) (ha : ∀ i, a (reflect (2*n+1) i)=a i)
    (hh : ∀ i, a (OddCyclicLift.idx n (i,false))=0) : ∀ j, a j=0 := by
  have H := sym_axis_ext n a (fun _ => 0) h0 ha (fun _ => rfl) hh
  intro j
  rw [H]

theorem selected_sym_active (r s : ℕ) (B : Fin ((2*r+1)*(2*s+1)) → ℤ)
    (hp : (2*r+1).Prime) (hq : (2*s+1).Prime)
    (hc : (2*r+1).Coprime (2*s+1)) {w : ℂ}
    (hw : IsPrimitiveRoot w ((2*r+1)*(2*s+1)))
    (hz : (∑ i, (B i:ℂ)*w^i.val)=0) (h0 : B 0=0)
    (ha : ∀ i, B (reflect ((2*r+1)*(2*s+1)) i)=B i)
    (S : Finset (Fin ((2*r+1)*(2*s+1)))) (hs : ∀ i∈S, B i≠0)
    (hm : MinimalZero (fun i => (B i:ℂ)*w^i.val) S)
    (hredp : ∃ i∈S, ∃ j∈S, i.val%(2*r+1)≠j.val%(2*r+1))
    (hredq : ∃ i∈S, ∃ j∈S, i.val%(2*s+1)≠j.val%(2*s+1)) :
    let A := fun i j => B (ResidueCoordinates.index (2*r+1) (2*s+1) (i,j))
    (∃ i, A (OddCyclicLift.idx r (i,false)) 0≠0) ∧
    (∃ j, A 0 (OddCyclicLift.idx s (j,false))≠0) := by
  classical
  let A := fun i j => B (ResidueCoordinates.index (2*r+1) (2*s+1) (i,j))
  obtain ⟨h00,hadd,hr,hs'⟩ := normalized_sym r s B hp hq hc hw hz h0 ha
  change (∃ i, A (OddCyclicLift.idx r (i,false)) 0≠0) ∧
    (∃ j, A 0 (OddCyclicLift.idx s (j,false))≠0)
  constructor
  · by_contra! h
    have H := sym_axis_zero r (fun i => A i 0) h00 hr h
    have hA (i : Fin (2*r+1)) (j : Fin (2*s+1)) :
        B (ResidueCoordinates.index (2*r+1) (2*s+1) (i,j))=A 0 j := by
      change A i j=A 0 j
      have he : A i j=A i 0+A 0 j := hadd i j
      rw [he,H i,zero_add]
    exact EvenSelectedAxis.selected_col_not_reduced _ _ hp hq hc hw B
      (fun j => A 0 j) h00 hA S hs hm hredq
  · by_contra! h
    have H := sym_axis_zero s (fun j => A 0 j) h00 hs' h
    have hA (i : Fin (2*r+1)) (j : Fin (2*s+1)) :
        B (ResidueCoordinates.index (2*r+1) (2*s+1) (i,j))=A i 0 := by
      change A i j=A i 0
      have he : A i j=A i 0+A 0 j := hadd i j
      rw [he,H j,add_zero]
    exact EvenSelectedAxis.selected_row_not_reduced _ _ hp hq hc hw B
      (fun i => A i 0) h00 hA S hs hm hredp

/-- A mask determines a symmetric normalized axis, independently of
the actual array being counted. -/
def axisMask (n : ℕ) (L : Finset (Fin n)) (j : Fin (2*n+1)) : ℤ :=
  if ∃ i∈L, j=OddCyclicLift.idx n (i,false) ∨ j=OddCyclicLift.idx n (i,true)
  then 1 else 0

theorem axisMask_zero (n : ℕ) (L : Finset (Fin n)) : axisMask n L 0=0 := by
  classical
  unfold axisMask
  apply if_neg
  rintro ⟨i,hi,h|h⟩
  · exact OddCyclicLift.idx_nonzero n (i,false) (congrArg Fin.val h.symm)
  · exact OddCyclicLift.idx_nonzero n (i,true) (congrArg Fin.val h.symm)

theorem axisMask_half (n : ℕ) (L : Finset (Fin n)) (i : Fin n) (d : Bool) :
    axisMask n L (OddCyclicLift.idx n (i,d))=if i∈L then 1 else 0 := by
  classical
  unfold axisMask
  by_cases hi : i∈L
  · rw [if_pos hi,if_pos]
    exact ⟨i,hi,by cases d <;> simp⟩
  · rw [if_neg hi,if_neg]
    rintro ⟨j,hj,h|h⟩
    · exact hi ((congrArg Prod.fst (OddCyclicLift.idx_injective n h)) ▸ hj)
    · exact hi ((congrArg Prod.fst (OddCyclicLift.idx_injective n h)) ▸ hj)

theorem axisMask_sym (n : ℕ) (L : Finset (Fin n)) (j : Fin (2*n+1)) :
    axisMask n L (reflect (2*n+1) j)=axisMask n L j := by
  by_cases hj : j.val=0
  · have he : j=0 := Fin.ext hj
    subst j
    have h0 : reflect (2*n+1) (0:Fin (2*n+1))=0 := by
      apply Fin.ext
      simp [reflect]
    rw [h0]
  · obtain ⟨⟨i,d⟩,he⟩ := OddCyclicLift.idx_surj_nonzero n j hj
    rw [← he,OddCyclicLift.reflect_idx,axisMask_half,axisMask_half]

theorem axis_reconstruct (n : ℕ) (a : Fin (2*n+1) → ℤ) (K : ℤ)
    (hK : K≠0) (h0 : a 0=0) (ha : ∀ i, a (reflect (2*n+1) i)=a i)
    (hh : ∀ i, a (OddCyclicLift.idx n (i,false))=0 ∨ a (OddCyclicLift.idx n (i,false))=K) :
    ∀ j, a j=K*axisMask n (CentralMixed.active
      (fun i => a (OddCyclicLift.idx n (i,false)))) j := by
  let L := CentralMixed.active (fun i => a (OddCyclicLift.idx n (i,false)))
  let b := fun j => K*axisMask n L j
  have H := sym_axis_ext n a b (by simp [b,h0,axisMask_zero]) ha
    (fun j => by simp only [b,axisMask_sym]) (by
      intro i
      change a _=K*axisMask n L _
      rw [axisMask_half]
      rcases hh i with h|h
      · simp [L,CentralMixed.active,h]
      · simp [L,CentralMixed.active,h,hK])
  intro j
  exact congrFun H j

def maskArray (r s : ℕ) (L : Finset (Fin r) × Finset (Fin s)) :
    Fin ((2*r+1)*(2*s+1)) → ℤ :=
  fun j => if h : (2*r+1).Coprime (2*s+1) then
    let z := (Equiv.ofBijective _ (ResidueCoordinates.index_bijective _ _ h)).symm j
    axisMask r L.1 z.1 - axisMask s L.2 z.2
  else 0

theorem selected_sym_mask (r s : ℕ) (B : Fin ((2*r+1)*(2*s+1)) → ℤ)
    (hp : (2*r+1).Prime) (hq : (2*s+1).Prime)
    (hc : (2*r+1).Coprime (2*s+1)) {w : ℂ}
    (hw : IsPrimitiveRoot w ((2*r+1)*(2*s+1)))
    (hz : (∑ i, (B i:ℂ)*w^i.val)=0) (h0 : B 0=0)
    (ha : ∀ i, B (reflect ((2*r+1)*(2*s+1)) i)=B i)
    (hC : CentralMixed.Conductors r s) (hL : (∑ i, |B i|)≤20)
    (S : Finset (Fin ((2*r+1)*(2*s+1)))) (hs : ∀ i∈S, B i≠0)
    (hm : MinimalZero (fun i => (B i:ℂ)*w^i.val) S)
    (hredp : ∃ i∈S, ∃ j∈S, i.val%(2*r+1)≠j.val%(2*r+1))
    (hredq : ∃ i∈S, ∃ j∈S, i.val%(2*s+1)≠j.val%(2*s+1)) :
    ∃ L : Finset (Fin r) × Finset (Fin s), ∃ K : ℤ,
      (K=1 ∨ K= -1) ∧
      CentralMixed.Inventory r s L.1.card L.2.card ∧
      (∑ i, |B i|)=2*CentralMixed.baseline r s L.1.card L.2.card ∧
      (∀ i, B i=K*maskArray r s L i) := by
  classical
  let A := fun i j => B (ResidueCoordinates.index (2*r+1) (2*s+1) (i,j))
  let a : Fin r → ℤ := fun i => A (OddCyclicLift.idx r (i,false)) 0
  let b : Fin s → ℤ := fun j => A 0 (OddCyclicLift.idx s (j,false))
  obtain ⟨h00,hadd,hr,hs'⟩ := normalized_sym r s B hp hq hc hw hz h0 ha
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := selected_sym_active r s B hp hq hc hw hz h0 ha S hs hm hredp hredq
  have hca : 1≤(CentralMixed.active a).card := Finset.card_pos.mpr ⟨i,by simp [CentralMixed.active,a,hi]⟩
  have hcb : 1≤(CentralMixed.active b).card := Finset.card_pos.mpr ⟨j,by simp [CentralMixed.active,b,hj]⟩
  have hmass := sym_half_mass r s B hp hq hc hw hz h0 ha
  change (∑ i, |B i|)=2*CentralMixed.weight a b at hmass
  obtain ⟨K,hK,hak,hbk,hI,hW⟩ := local_unit_axes a b hC hca hcb (by omega)
  have hne : K≠0 := by rcases hK with h|h <;> omega
  have h1 := axis_reconstruct r (fun i => A i 0) K hne h00 hr hak
  have h2 := axis_reconstruct s (fun j => A 0 j) (-K) (by omega) h00 hs' hbk
  refine ⟨(CentralMixed.active a,CentralMixed.active b),K,hK,hI,by rw [hmass,hW],?_⟩
  intro x
  let E := Equiv.ofBijective _ (ResidueCoordinates.index_bijective _ _ hc)
  obtain ⟨⟨i,j⟩,rfl⟩ := E.surjective x
  change A i j = K*maskArray r s (CentralMixed.active a,CentralMixed.active b) (E (i,j))
  have he : A i j=A i 0+A 0 j := hadd i j
  rw [he,h1 i,h2 j]
  unfold maskArray
  rw [dif_pos hc]
  change _ = K*(axisMask r (CentralMixed.active a) (E.symm (E (i,j))).1 -
    axisMask s (CentralMixed.active b) (E.symm (E (i,j))).2)
  rw [Equiv.symm_apply_apply]
  ring

end PathUAM.EvenLargeMixedCount
#print axioms PathUAM.EvenLargeMixedCount.sym_axis_ext
#print axioms PathUAM.EvenLargeMixedCount.sym_axis_zero
#print axioms PathUAM.EvenLargeMixedCount.selected_sym_active
#print axioms PathUAM.EvenLargeMixedCount.axisMask_zero
#print axioms PathUAM.EvenLargeMixedCount.axisMask_half
#print axioms PathUAM.EvenLargeMixedCount.axisMask_sym
#print axioms PathUAM.EvenLargeMixedCount.axis_reconstruct
#print axioms PathUAM.EvenLargeMixedCount.selected_sym_mask
