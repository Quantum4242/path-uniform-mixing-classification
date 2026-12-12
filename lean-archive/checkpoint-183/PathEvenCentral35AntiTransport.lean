import PathUAM.PathEvenCentral35SymTransport

/-! DP III §4.4. Actual antisymmetric 35 arrays, including a selected
mixed block that need not exhaust the entire central coset. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenCentral35
open Localization Conductor385Closure EvenLargeMixedCount

theorem anti_axes_mass (B : Fin 35 → ℤ) {w : ℂ}
    (hw : IsPrimitiveRoot w 35)
    (hz : (∑ i, (B i:ℂ)*w^i.val)=0) (h0 : B 0=0)
    (ha : ∀ i, B (reflect 35 i)= -B i) :
    (∑ i, |B i|)=2*(antiWeight (axes B).1 (axes B).2.1
      (axes B).2.2.1 (axes B).2.2.2.1 (axes B).2.2.2.2 : ℤ) := by
  have H := EvenAntiTransport.kernel_half_mass 2 3 B (by decide) (by decide) (by decide) hw hz h0 ha
  change (∑ i, |B i|)=_ at H
  rw [H]
  unfold axes antiWeight EvenAntiSupport.halfMass
  norm_num [Fin.sum_univ_succ, Fin.succ, Int.natCast_natAbs] <;> ring

theorem selected_anti_active (B : Fin 35 → ℤ) {w : ℂ}
    (hw : IsPrimitiveRoot w 35)
    (hz : (∑ i, (B i:ℂ)*w^i.val)=0) (h0 : B 0=0)
    (ha : ∀ i, B (reflect 35 i)= -B i)
    (S : Finset (Fin 35)) (hs : ∀ i∈S,B i≠0)
    (hm : MinimalZero (fun i => (B i:ℂ)*w^i.val) S)
    (h5 : ∃ i∈S, ∃ j∈S, i.val%5≠j.val%5)
    (h7 : ∃ i∈S, ∃ j∈S, i.val%7≠j.val%7) :
    mixed (axes B) := by
  let A := fun i j => B (ResidueCoordinates.index 5 7 (i,j))
  obtain ⟨h00,hadd,hr,hc⟩ := EvenAntiTransport.normalized_anti 2 3 B (by decide) (by decide)
    (by decide) hw hz h0 ha
  constructor
  · by_contra! h
    have hh : ∀ i : Fin 2, A (OddCyclicLift.idx 2 (i,false)) 0=0 := by
      intro i
      fin_cases i
      · exact h.1
      · exact h.2
    have H := EvenPureAxis.anti_axis_zero 2 (fun i => A i 0) h00 hr hh
    have hA : ∀ i j, B (ResidueCoordinates.index 5 7 (i,j))=A 0 j := by
      intro i j
      change A i j=A 0 j
      rw [hadd i j,H i,zero_add]
    exact EvenSelectedAxis.selected_col_not_reduced 5 7 (by decide) (by decide)
      (by decide) hw B (fun j => A 0 j) h00 hA S hs hm h7
  · by_contra! h
    have hh : ∀ j : Fin 3, A 0 (OddCyclicLift.idx 3 (j,false))=0 := by
      intro j
      fin_cases j
      · exact h.1
      · exact h.2.1
      · exact h.2.2
    have H := EvenPureAxis.anti_axis_zero 3 (fun j => A 0 j) h00 hc hh
    have hA : ∀ i j, B (ResidueCoordinates.index 5 7 (i,j))=A i 0 := by
      intro i j
      change A i j=A i 0
      rw [hadd i j,H j,add_zero]
    exact EvenSelectedAxis.selected_row_not_reduced 5 7 (by decide) (by decide)
      (by decide) hw B (fun i => A i 0) h00 hA S hs hm h5

theorem actual_anti_catalog (B : Fin 35 → ℤ) {w : ℂ}
    (hw : IsPrimitiveRoot w 35)
    (hz : (∑ i, (B i:ℂ)*w^i.val)=0) (h0 : B 0=0)
    (ha : ∀ i, B (reflect 35 i)= -B i)
    (hL : (∑ i, |B i|)≤20)
    (S : Finset (Fin 35)) (hs : ∀ i∈S,B i≠0)
    (hm : MinimalZero (fun i => (B i:ℂ)*w^i.val) S)
    (h5 : ∃ i∈S, ∃ j∈S, i.val%5≠j.val%5)
    (h7 : ∃ i∈S, ∃ j∈S, i.val%7≠j.val%7) :
    axes B∈antiCatalog := by
  have H := anti_axes_mass B hw hz h0 ha
  have hW : antiWeight (axes B).1 (axes B).2.1
      (axes B).2.2.1 (axes B).2.2.2.1 (axes B).2.2.2.2≤10 := by omega
  have hmixed := selected_anti_active B hw hz h0 ha S hs hm h5 h7
  exact mixed_anti_catalog _ _ _ _ _ hW hmixed.1 hmixed.2

theorem anti_axes_injective (B D : Fin 35 → ℤ) {w : ℂ}
    (hw : IsPrimitiveRoot w 35)
    (hzB : (∑ i, (B i:ℂ)*w^i.val)=0) (hzD : (∑ i, (D i:ℂ)*w^i.val)=0)
    (hB0 : B 0=0) (hD0 : D 0=0)
    (hB : ∀ i,B (reflect 35 i)= -B i)
    (hD : ∀ i,D (reflect 35 i)= -D i)
    (he : axes B=axes D) : B=D := by
  let A := fun i j => B (ResidueCoordinates.index 5 7 (i,j))
  let C := fun i j => D (ResidueCoordinates.index 5 7 (i,j))
  obtain ⟨ha0,ha,har,has⟩ := EvenAntiTransport.normalized_anti 2 3 B (by decide) (by decide) (by decide) hw hzB hB0 hB
  obtain ⟨hc0,hc,hcr,hcs⟩ := EvenAntiTransport.normalized_anti 2 3 D (by decide) (by decide) (by decide) hw hzD hD0 hD
  have hR := EvenPureAxis.anti_axis_zero 2 (fun i => A i 0-C i 0)
    (by change A 0 0-C 0 0=0; rw [ha0,hc0,sub_zero])
    (by intro i; change A (reflect 5 i) 0-C (reflect 5 i) 0=-(A i 0-C i 0)
        rw [har i,hcr i]; ring)
    (by intro i; fin_cases i
        · exact sub_eq_zero.mpr (congrArg Prod.fst he)
        · exact sub_eq_zero.mpr (congrArg (fun x : Axis => x.2.1) he))
  have hS := EvenPureAxis.anti_axis_zero 3 (fun j => A 0 j-C 0 j)
    (by change A 0 0-C 0 0=0; rw [ha0,hc0,sub_zero])
    (by intro j; change A 0 (reflect 7 j)-C 0 (reflect 7 j)=-(A 0 j-C 0 j)
        rw [has j,hcs j]; ring)
    (by intro j; fin_cases j
        · exact sub_eq_zero.mpr (congrArg (fun x : Axis => x.2.2.1) he)
        · exact sub_eq_zero.mpr (congrArg (fun x : Axis => x.2.2.2.1) he)
        · exact sub_eq_zero.mpr (congrArg (fun x : Axis => x.2.2.2.2) he))
  funext k
  obtain ⟨⟨i,j⟩,rfl⟩ := (ResidueCoordinates.index_bijective 5 7 (by decide)).surjective k
  change A i j=C i j
  calc
    A i j=A i 0+A 0 j := ha i j
    _=C i 0+C 0 j := by rw [sub_eq_zero.mp (hR i),sub_eq_zero.mp (hS j)]
    _=C i j := (hc i j).symm

theorem anti_array_count (R : Finset (Fin 35 → ℤ)) {w : ℂ}
    (hw : IsPrimitiveRoot w 35)
    (hR : ∀ B∈R, (∑ i, (B i:ℂ)*w^i.val)=0 ∧ B 0=0 ∧
      (∀ i,B (reflect 35 i)= -B i) ∧ axes B∈antiCatalog) :
    R.card≤24 := by
  classical
  have hcard : (R.image axes).card=R.card := by
    apply Finset.card_image_of_injOn
    intro B hB D hD he
    obtain ⟨hzB,hB0,hB',_⟩ := hR B hB
    obtain ⟨hzD,hD0,hD',_⟩ := hR D hD
    exact anti_axes_injective B D hw hzB hzD hB0 hD0 hB' hD' he
  have hsub : R.image axes⊆antiCatalog := by
    intro x hx
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hx
    exact (hR B hB).2.2.2
  have H := Finset.card_le_card hsub
  rwa [hcard,anti_catalog_card] at H

end PathUAM.EvenCentral35
#print axioms PathUAM.EvenCentral35.anti_axes_mass
#print axioms PathUAM.EvenCentral35.selected_anti_active
#print axioms PathUAM.EvenCentral35.actual_anti_catalog
#print axioms PathUAM.EvenCentral35.anti_axes_injective
#print axioms PathUAM.EvenCentral35.anti_array_count
