import PathUAM.PathEvenSectorInventory

/-! The canonical complete parity sectors of the physical positive modes. -/
noncomputable section
namespace PathUAM.EvenGlobalCover
open EvenParity
def sectorSize (m : ℕ) (b : Bool) : ℕ := if b then (m+1)/2 else m/2

def sectorEmbedding (m : ℕ) (b : Bool) : Fin (sectorSize m b) ↪ Fin m where
  toFun i := ⟨2*i.val+(if b then 0 else 1),by
    have h := i.isLt
    cases b <;> simp [sectorSize] at h ⊢ <;> omega⟩
  inj' := by
    intro i j h
    apply Fin.ext
    have H := congrArg Fin.val h
    change 2*i.val+(if b then 0 else 1)=2*j.val+(if b then 0 else 1) at H
    omega

theorem sectorEmbedding_parity (m : ℕ) (b : Bool) (i : Fin (sectorSize m b)) :
    ((sectorEmbedding m b i).val+1)%2=(if b then 1 else 0) := by
  change (2*i.val+(if b then 0 else 1)+1)%2=_
  cases b <;> simp <;> omega

theorem sectorEmbedding_complete (m : ℕ) (b : Bool) (j : Fin m)
    (hj : (j.val+1)%2=(if b then 1 else 0)) :
    j∈sector (sectorEmbedding m b) := by
  have hlt := j.isLt
  have h : j.val/2<sectorSize m b := by
    cases b <;> simp [sectorSize] at hj ⊢ <;> omega
  let i : Fin (sectorSize m b) := ⟨j.val/2,h⟩
  apply Finset.mem_map.mpr
  refine ⟨i,Finset.mem_univ _,?_⟩
  apply Fin.ext
  change 2*(j.val/2)+(if b then 0 else 1)=j.val
  cases b <;> simp at hj ⊢ <;> omega

theorem sectorSize_large (m : ℕ) (b : Bool) (hm : 70≤m) :
    35≤sectorSize m b := by
  cases b <;> simp [sectorSize] <;> omega

end PathUAM.EvenGlobalCover
#print axioms PathUAM.EvenGlobalCover.sectorEmbedding_parity
#print axioms PathUAM.EvenGlobalCover.sectorEmbedding_complete
#print axioms PathUAM.EvenGlobalCover.sectorSize_large
