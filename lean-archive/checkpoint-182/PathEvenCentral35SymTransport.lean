import PathUAM.PathEvenCentral35Anti
import PathUAM.PathEvenLargeSymMask

/-! DP III §4.4. Transport genuine symmetric 35 arrays to the
certified five-axis catalogue. The local zero evaluation and reduction
witnesses are kept explicit. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenCentral35
open Localization Conductor385Closure EvenLargeMixedCount

def axes (B : Fin 35 → ℤ) : Axis :=
  let A := fun i j => B (ResidueCoordinates.index 5 7 (i,j))
  (A (OddCyclicLift.idx 2 (0,false)) 0,
   A (OddCyclicLift.idx 2 (1,false)) 0,
   A 0 (OddCyclicLift.idx 3 (0,false)),
   A 0 (OddCyclicLift.idx 3 (1,false)),
   A 0 (OddCyclicLift.idx 3 (2,false)))

theorem sym_axes_mass (B : Fin 35 → ℤ) {w : ℂ}
    (hw : IsPrimitiveRoot w 35)
    (hz : (∑ i, (B i:ℂ)*w^i.val)=0) (h0 : B 0=0)
    (ha : ∀ i, B (reflect 35 i)=B i) :
    (∑ i, |B i|)=2*(Q35.axisWeight (axes B).1 (axes B).2.1
      (axes B).2.2.1 (axes B).2.2.2.1 (axes B).2.2.2.2 : ℤ) := by
  have H := sym_half_mass 2 3 B (by decide) (by decide) (by decide) hw hz h0 ha
  change (∑ i, |B i|)=_ at H
  rw [H]
  unfold axes Q35.axisWeight CentralMixed.weight
  norm_num [Fin.sum_univ_succ, Fin.succ, Int.natCast_natAbs] <;> ring

theorem actual_sym_catalog (B : Fin 35 → ℤ) {w : ℂ}
    (hw : IsPrimitiveRoot w 35)
    (hz : (∑ i, (B i:ℂ)*w^i.val)=0) (h0 : B 0=0)
    (ha : ∀ i, B (reflect 35 i)=B i)
    (hL : (∑ i, |B i|)≤20)
    (S : Finset (Fin 35)) (hs : ∀ i∈S,B i≠0)
    (hm : MinimalZero (fun i => (B i:ℂ)*w^i.val) S)
    (h5 : ∃ i∈S, ∃ j∈S, i.val%5≠j.val%5)
    (h7 : ∃ i∈S, ∃ j∈S, i.val%7≠j.val%7) :
    axes B∈symCatalog := by
  have H := sym_axes_mass B hw hz h0 ha
  have hW : Q35.axisWeight (axes B).1 (axes B).2.1
      (axes B).2.2.1 (axes B).2.2.2.1 (axes B).2.2.2.2≤10 := by omega
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := selected_sym_active 2 3 B (by decide)
    (by decide) (by decide) hw hz h0 ha S hs hm h5 h7
  have hA : (axes B).1≠0 ∨ (axes B).2.1≠0 := by
    fin_cases i <;> first | exact Or.inl hi | exact Or.inr hi
  have hB : (axes B).2.2.1≠0 ∨ (axes B).2.2.2.1≠0 ∨ (axes B).2.2.2.2≠0 := by
    fin_cases j <;> first | exact Or.inl hj | exact Or.inr (Or.inl hj) | exact Or.inr (Or.inr hj)
  exact mixed_axis_catalog _ _ _ _ _ hW hA hB

theorem sym_axes_injective (B D : Fin 35 → ℤ) {w : ℂ}
    (hw : IsPrimitiveRoot w 35)
    (hzB : (∑ i, (B i:ℂ)*w^i.val)=0) (hzD : (∑ i, (D i:ℂ)*w^i.val)=0)
    (hB0 : B 0=0) (hD0 : D 0=0)
    (hB : ∀ i,B (reflect 35 i)=B i)
    (hD : ∀ i,D (reflect 35 i)=D i)
    (he : axes B=axes D) : B=D := by
  let A := fun i j => B (ResidueCoordinates.index 5 7 (i,j))
  let C := fun i j => D (ResidueCoordinates.index 5 7 (i,j))
  obtain ⟨ha0,ha,har,has⟩ := normalized_sym 2 3 B (by decide) (by decide) (by decide) hw hzB hB0 hB
  obtain ⟨hc0,hc,hcr,hcs⟩ := normalized_sym 2 3 D (by decide) (by decide) (by decide) hw hzD hD0 hD
  have hr : (fun i => A i 0)=(fun i => C i 0) := by
    apply sym_axis_ext 2 _ _ (ha0.trans hc0.symm) har hcr
    intro i
    fin_cases i
    · exact congrArg Prod.fst he
    · exact congrArg (fun x : Axis => x.2.1) he
  have hs : (fun j => A 0 j)=(fun j => C 0 j) := by
    apply sym_axis_ext 3 _ _ (ha0.trans hc0.symm) has hcs
    intro j
    fin_cases j
    · exact congrArg (fun x : Axis => x.2.2.1) he
    · exact congrArg (fun x : Axis => x.2.2.2.1) he
    · exact congrArg (fun x : Axis => x.2.2.2.2) he
  funext k
  obtain ⟨⟨i,j⟩,rfl⟩ := (ResidueCoordinates.index_bijective 5 7 (by decide)).surjective k
  change A i j=C i j
  calc
    A i j=A i 0+A 0 j := ha i j
    _=C i 0+C 0 j := by rw [congrFun hr i,congrFun hs j]
    _=C i j := (hc i j).symm

theorem sym_array_count (R : Finset (Fin 35 → ℤ)) {w : ℂ}
    (hw : IsPrimitiveRoot w 35)
    (hR : ∀ B∈R, (∑ i, (B i:ℂ)*w^i.val)=0 ∧ B 0=0 ∧
      (∀ i,B (reflect 35 i)=B i) ∧ axes B∈symCatalog) :
    R.card≤44 := by
  classical
  have hcard : (R.image axes).card=R.card := by
    apply Finset.card_image_of_injOn
    intro B hB D hD he
    obtain ⟨hzB,hB0,hB',_⟩ := hR B hB
    obtain ⟨hzD,hD0,hD',_⟩ := hR D hD
    exact sym_axes_injective B D hw hzB hzD hB0 hD0 hB' hD' he
  have hsub : R.image axes⊆symCatalog := by
    intro x hx
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hx
    exact (hR B hB).2.2.2
  have H := Finset.card_le_card hsub
  rwa [hcard,sym_catalog_card] at H

end PathUAM.EvenCentral35
#print axioms PathUAM.EvenCentral35.sym_axes_mass
#print axioms PathUAM.EvenCentral35.actual_sym_catalog
#print axioms PathUAM.EvenCentral35.sym_axes_injective
#print axioms PathUAM.EvenCentral35.sym_array_count
