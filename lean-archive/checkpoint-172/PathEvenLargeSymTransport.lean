import PathUAM.PathEvenSelectedAxis
import PathUAM.PathEvenLargeMixedCount

/-! DP III §4.3. Symmetric CRT kernel transport and local classification.
Reuse the already certified CentralMixed weight and intersection lemmas;
unlike Part I, no charge or even physical weight constraint is imposed. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenLargeMixedCount
open Conductor385Closure
local instance (n : ℕ) : NeZero (2*n+1) := ⟨by omega⟩
local instance (r s : ℕ) : NeZero ((2*r+1)*(2*s+1)) :=
  ⟨Nat.mul_ne_zero (by omega) (by omega)⟩

theorem normalized_sym (r s : ℕ) (B : Fin ((2*r+1)*(2*s+1)) → ℤ)
    (hp : (2*r+1).Prime) (hq : (2*s+1).Prime)
    (hc : (2*r+1).Coprime (2*s+1)) {w : ℂ}
    (hw : IsPrimitiveRoot w ((2*r+1)*(2*s+1)))
    (hz : (∑ i, (B i:ℂ)*w^i.val)=0) (h0 : B 0=0)
    (ha : ∀ i, B (reflect ((2*r+1)*(2*s+1)) i)=B i) :
    let A := fun i j => B (ResidueCoordinates.index (2*r+1) (2*s+1) (i,j))
    A 0 0=0 ∧ (∀ i j, A i j=A i 0+A 0 j) ∧
    (∀ i, A (reflect (2*r+1) i) 0=A i 0) ∧
    (∀ j, A 0 (reflect (2*s+1) j)=A 0 j) := by
  let A := fun i j => B (ResidueCoordinates.index (2*r+1) (2*s+1) (i,j))
  have h00 : ResidueCoordinates.index (2*r+1) (2*s+1) (0,0)=0 := by
    apply Fin.ext
    simp [ResidueCoordinates.index]
  have hA0 : A 0 0=0 := by change B _=0; rw [h00,h0]
  have hadd := (ResidueCoordinates.cyclic_kernel_iff _ _ hp hq hc hw B).mp hz
  exact ⟨hA0,CentralHalfTransport.normalized_axes A hA0 hadd,
    fun i => by change B _=B _; rw [EvenAntiTransport.row_reflect,ha],
    fun j => by change B _=B _; rw [EvenAntiTransport.col_reflect,ha]⟩

theorem sym_half_mass (r s : ℕ) (B : Fin ((2*r+1)*(2*s+1)) → ℤ)
    (hp : (2*r+1).Prime) (hq : (2*s+1).Prime)
    (hc : (2*r+1).Coprime (2*s+1)) {w : ℂ}
    (hw : IsPrimitiveRoot w ((2*r+1)*(2*s+1)))
    (hz : (∑ i, (B i:ℂ)*w^i.val)=0) (h0 : B 0=0)
    (ha : ∀ i, B (reflect ((2*r+1)*(2*s+1)) i)=B i) :
    let A := fun i j => B (ResidueCoordinates.index (2*r+1) (2*s+1) (i,j))
    (∑ i, |B i|)=2*CentralMixed.weight
      (fun i => A (OddCyclicLift.idx r (i,false)) 0)
      (fun j => A 0 (OddCyclicLift.idx s (j,false))) := by
  let A := fun i j => B (ResidueCoordinates.index (2*r+1) (2*s+1) (i,j))
  obtain ⟨h00,hadd,hr,hs⟩ := normalized_sym r s B hp hq hc hw hz h0 ha
  rw [EvenAntiTransport.crt_mass r s B hc]
  change (∑ i, ∑ j, |A i j|)=_
  calc
    (∑ i, ∑ j, |A i j|)=∑ i, ∑ j, |A i 0+A 0 j| := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      have he : A i j=A i 0+A 0 j := hadd i j
      rw [he]
    _ = _ := by
      unfold CentralMixed.weight
      exact CentralHalfTransport.array_statistic (fun i => A i 0) (fun j => A 0 j)
        h00 h00 hr hs abs (by simp)

theorem local_unit_axes {r s : ℕ} (a : Fin r → ℤ) (b : Fin s → ℤ)
    (hC : CentralMixed.Conductors r s) (ha : 1≤(CentralMixed.active a).card)
    (hb : 1≤(CentralMixed.active b).card) (hL : CentralMixed.weight a b≤10) :
    ∃ K : ℤ, (K=1 ∨ K= -1) ∧
      (∀ i, a i=0 ∨ a i=K) ∧ (∀ j, b j=0 ∨ b j= -K) ∧
      CentralMixed.Inventory r s (CentralMixed.active a).card (CentralMixed.active b).card ∧
      CentralMixed.weight a b=
        CentralMixed.baseline r s (CentralMixed.active a).card (CentralMixed.active b).card := by
  obtain ⟨K,hK,hak,hbk⟩ := CentralMixed.opposite_axes a b hC ha hb hL
  obtain ⟨hw,_⟩ := CentralMixed.weight_charge_of_axes a b K hK hak hbk
  have ha' : (CentralMixed.active a).card≤r := by simpa using Finset.card_le_univ (CentralMixed.active a)
  have hb' : (CentralMixed.active b).card≤s := by simpa using Finset.card_le_univ (CentralMixed.active b)
  have H := CentralMixed.baseline_bound a b
  have hI := CentralMixed.inventory r s (CentralMixed.active a).card (CentralMixed.active b).card hC
    (by exact_mod_cast ha) (by exact_mod_cast ha') (by exact_mod_cast hb) (by exact_mod_cast hb') (by omega)
  obtain ⟨_,_,hbase⟩ := CentralMixed.inventory_bounds _ _ _ _ hI
  have hpos : 0<|K| := abs_pos.mpr hK
  have h1 : |K|=1 := by
    by_contra hn
    have h2 : 2≤|K| := by omega
    have H' := mul_le_mul_of_nonneg_right hbase (abs_nonneg K)
    omega
  have hk : K=1 ∨ K= -1 := by
    by_cases h : 0≤K
    · rw [abs_of_nonneg h] at h1; exact Or.inl h1
    · rw [abs_of_nonpos (by omega : K≤0)] at h1; exact Or.inr (by omega)
  exact ⟨K,hk,hak,hbk,hI,by rw [hw,h1,mul_one]⟩

end PathUAM.EvenLargeMixedCount
#print axioms PathUAM.EvenLargeMixedCount.normalized_sym
#print axioms PathUAM.EvenLargeMixedCount.sym_half_mass
#print axioms PathUAM.EvenLargeMixedCount.local_unit_axes
