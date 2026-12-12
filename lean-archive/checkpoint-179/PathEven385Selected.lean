import PathUAM.PathZZZZZZZZZZZZZZZZZZZZZZZCyclic385
import PathUAM.PathEvenHalfSelected

/-! DP III §4.5. Exclude a selected reduced 385-block in a centered
signed cyclic vector, using the existing certified slice theorem.
The selected block need not initially be its entire support. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.Even385Selected
open Localization SupportGap Conductor385Closure

theorem selected_excluded (B : Fin 385 → ℤ) {w : ℂ}
    (hw : IsPrimitiveRoot w 385) (ε : ℤ) (hε : ε=1 ∨ ε= -1)
    (h0 : B 0=0) (href : ∀ i, B (reflect 385 i)=ε*B i)
    (hz : (∑ i, (B i:ℂ)*w^i.val)=0)
    (hL : (∑ i, (B i).natAbs)≤20)
    (T : Finset (Fin 385)) (hT : ∀ i∈T, B i≠0)
    (hm : MinimalZero (fun i => (B i:ℂ)*w^i.val) T)
    (hbig : 19≤T.card)
    (h5 : ∃ a∈T, ∃ b∈T, a.val%5≠b.val%5)
    (h7 : ∃ a∈T, ∃ b∈T, a.val%7≠b.val%7)
    (h11 : ∃ a∈T, ∃ b∈T, a.val%11≠b.val%11) : False := by
  classical
  let S := Finset.univ.filter (fun i : Fin 385 => B i≠0)
  have hs (i : Fin 385) : i∈S ↔ B i≠0 := by simp [S]
  have hsub : T⊆S := fun i hi => (hs i).mpr (hT i hi)
  have hmass : (∑ i∈S,(B i).natAbs)=∑ i,(B i).natAbs := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hzero : B i=0 := by by_contra h; exact hi ((hs i).mpr h)
    simp [hzero]
  have hsz : S.card≤20 := by
    have hle : S.card≤∑ i∈S,(B i).natAbs := by
      rw [Finset.card_eq_sum_ones]
      apply Finset.sum_le_sum
      intro i hi
      have hn := (hs i).mp hi
      omega
    omega
  have hzero : (∑ i∈S,(B i:ℂ)*w^i.val)=0 := by
    have he : (∑ i∈S,(B i:ℂ)*w^i.val)=∑ i,(B i:ℂ)*w^i.val := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have hB : B i=0 := by by_contra h; exact hi ((hs i).mpr h)
      simp [hB]
    exact he.trans hz
  have hterm (i : Fin 385) (hi : i∈S) : (B i:ℂ)*w^i.val≠0 :=
    mul_ne_zero (by exact_mod_cast (hs i).mp hi)
      (pow_ne_zero _ (hw.ne_zero (by decide)))
  have he := large_block_exhausts (fun i : Fin 385 => (B i:ℂ)*w^i.val)
    S T hsub hzero hm.2.1 hterm hsz hbig
  subst T
  exact Cyclic385.exclude_cyclic hw B ε hε h0 href S hs hm
    (by omega) h5 h7 h11

end PathUAM.Even385Selected
#print axioms PathUAM.Even385Selected.selected_excluded
