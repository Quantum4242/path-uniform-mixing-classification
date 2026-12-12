import PathUAM.PathEvenSelectedAxis
import PathUAM.PathZZZZZZZZZZZZZZZZZZZZNoncentral35
import PathUAM.PathEvenSignedLabelCount

/-! DP III §4.4. A genuinely reduced noncentral 35-coset of mass
at most ten is a signed rectangle. No charge restriction is imposed.
The local cardinality bound is 70, prior to orbit packing. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenNoncentral35
open Localization

def rectangle (a : Fin 5 × Fin 7) : Fin 35 → ℤ :=
  fun x =>
    let E := Equiv.ofBijective _ (ResidueCoordinates.index_bijective 5 7 (by decide))
    let z := E.symm x
    (if z.1=a.1 then 1 else 0)-(if z.2=a.2 then 1 else 0)

theorem rectangle_unit (a : Fin 5 × Fin 7) (x : Fin 35) :
    (rectangle a x).natAbs≤1 := by
  unfold rectangle
  split <;> split <;> decide

theorem mixed_rectangle (B : Fin 35 → ℤ) {w : ℂ}
    (hw : IsPrimitiveRoot w 35)
    (S : Finset (Fin 35)) (hs : ∀ i,i∈S ↔ B i≠0)
    (hm : MinimalZero (fun i => (B i:ℂ)*w^i.val) S)
    (hL : (∑ i, |B i|)≤10)
    (h5 : ∃ a∈S, ∃ b∈S, a.val%5≠b.val%5)
    (h7 : ∃ a∈S, ∃ b∈S, a.val%7≠b.val%7) :
    ∃ a : Fin 5 × Fin 7, B=rectangle a ∨ B= -rectangle a := by
  classical
  have hz : (∑ i, (B i:ℂ)*w^i.val)=0 := by
    have he : (∑ i∈S,(B i:ℂ)*w^i.val)=∑ i,(B i:ℂ)*w^i.val := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have hB : B i=0 := by by_contra h; exact hi ((hs i).mpr h)
      simp [hB]
    exact he.symm.trans hm.2.1
  obtain ⟨a,b,hA⟩ := (ResidueCoordinates.cyclic_kernel_iff 5 7
    (by decide) (by decide) (by decide) hw B).mp hz
  have ha : ∃ i k, a i≠a k := by
    by_contra! h
    exact EvenPureAxis.pure_col_not_reduced 5 7 (by decide) (by decide) hw B
      (fun j => a 0+b j) (fun i j => by rw [hA,h i 0]) S hs hm h7
  have hb : ∃ j k, b j≠b k := by
    by_contra! h
    exact EvenPureAxis.pure_row_not_reduced 5 7 (by decide) (by decide) hw B
      (fun i => a i+b 0) (fun i j => by rw [hA,h j 0]) S hs hm h5
  have hmass : Noncentral35.weight a b≤10 := by
    have he := EvenAntiTransport.crt_mass 2 3 B (by decide)
    change (∑ i, |B i|)=∑ i : Fin 5, ∑ j : Fin 7,
      |B (ResidueCoordinates.index 5 7 (i,j))| at he
    simp_rw [hA] at he
    unfold Noncentral35.weight Noncentral35.columnCost
    rw [Finset.sum_comm,← he]
    exact hL
  obtain ⟨i0,j0,K,hK,hrec⟩ := Noncentral35.mixed_shape a b ha hb hmass
  let E := Equiv.ofBijective _ (ResidueCoordinates.index_bijective 5 7 (by decide))
  have H : ∀ i j, B (E (i,j))=K*rectangle (i0,j0) (E (i,j)) := by
    intro i j
    change B (ResidueCoordinates.index 5 7 (i,j))=_
    rw [hA,hrec]
    unfold rectangle
    change _=K*((if (E.symm (E (i,j))).1=i0 then 1 else 0)-
      (if (E.symm (E (i,j))).2=j0 then 1 else 0))
    rw [Equiv.symm_apply_apply]
    by_cases hi : i=i0 <;> by_cases hj : j=j0 <;> simp [hi,hj]
  refine ⟨(i0,j0),?_⟩
  rcases hK with hk|hk
  · left
    funext x
    obtain ⟨⟨i,j⟩,rfl⟩ := E.surjective x
    simpa [hk] using H i j
  · right
    funext x
    obtain ⟨⟨i,j⟩,rfl⟩ := E.surjective x
    simpa [hk,Pi.neg_apply] using H i j

theorem rectangle_count (R : Finset (Fin 35 → ℤ))
    (hR : ∀ B∈R, ∃ a : Fin 5 × Fin 7, B=rectangle a ∨ B= -rectangle a) :
    R.card≤70 := by
  classical
  have H : ∀ B∈R, ∃ a∈(Finset.univ : Finset (Fin 5 × Fin 7)), ∃ d : Bool,
      B=EvenSignedLabelCount.signed rectangle a d := by
    intro B hB
    obtain ⟨a,ha|ha⟩ := hR B hB
    · exact ⟨a,Finset.mem_univ _,true,by simpa [EvenSignedLabelCount.signed] using ha⟩
    · exact ⟨a,Finset.mem_univ _,false,by simpa [EvenSignedLabelCount.signed] using ha⟩
  have hc := EvenSignedLabelCount.one_count (Finset.univ : Finset (Fin 5 × Fin 7)) rectangle R H
  simpa using hc

end PathUAM.EvenNoncentral35
#print axioms PathUAM.EvenNoncentral35.rectangle_unit
#print axioms PathUAM.EvenNoncentral35.mixed_rectangle
#print axioms PathUAM.EvenNoncentral35.rectangle_count
