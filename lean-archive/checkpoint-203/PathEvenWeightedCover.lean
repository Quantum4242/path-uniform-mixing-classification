import PathUAM.PathEvenPureSignatureCount

/-! DP III §5: a finite weighted cover. Multiplicity and absolute
coefficient type are kept separate, so overlapping geometric covers
are valid upper bounds without a disjointness assumption. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenGlobalCover

theorem weighted_cover {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (R : Finset α) (I : Finset ι) (S : ι → Finset α)
    (cost : α → ℝ) (bound : ι → ℝ) (N : ι → ℕ)
    (hnonneg : ∀ c∈I.biUnion S,0≤cost c)
    (hcover : ∀ c∈R,∃ i∈I,c∈S i)
    (hbound : ∀ i∈I,∀ c∈S i,cost c≤bound i)
    (hpos : ∀ i∈I,0≤bound i)
    (hcount : ∀ i∈I,(S i).card≤N i) :
    (∑ c∈R,cost c)≤∑ i∈I,(N i:ℝ)*bound i := by
  classical
  have hsub : R⊆I.biUnion S := by
    intro c hc
    obtain ⟨i,hi,hc'⟩ := hcover c hc
    exact Finset.mem_biUnion.mpr ⟨i,hi,hc'⟩
  have hsum (J : Finset ι) (hJ : ∀ c∈J.biUnion S,0≤cost c) :
      (∑ c∈J.biUnion S,cost c)≤∑ i∈J,∑ c∈S i,cost c := by
    induction J using Finset.induction_on with
    | empty => simp
    | @insert i J hi ih =>
      have hJ' : ∀ c∈J.biUnion S,0≤cost c := by
        intro c hc
        obtain ⟨j,hj,hcj⟩ := Finset.mem_biUnion.mp hc
        exact hJ c (Finset.mem_biUnion.mpr ⟨j,Finset.mem_insert_of_mem hj,hcj⟩)
      have hSi : ∀ c∈S i,0≤cost c := by
        intro c hc
        exact hJ c (Finset.mem_biUnion.mpr ⟨i,Finset.mem_insert_self _ _,hc⟩)
      rw [Finset.biUnion_insert,Finset.sum_insert hi]
      have H : (∑ c∈S i∪J.biUnion S,cost c)≤
          (∑ c∈S i,cost c)+(∑ c∈J.biUnion S,cost c) := by
        rw [← Finset.sum_union_inter]
        have hh : 0≤∑ c∈S i∩J.biUnion S,cost c :=
          Finset.sum_nonneg (fun c hc => hSi c (Finset.mem_inter.mp hc).1)
        linarith
      have H' := ih hJ'
      linarith
  calc
    _≤∑ c∈I.biUnion S,cost c :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun c hc _ => hnonneg c hc)
    _≤∑ i∈I,∑ c∈S i,cost c := hsum I hnonneg
    _≤∑ i∈I,(N i:ℝ)*bound i := by
      apply Finset.sum_le_sum
      intro i hi
      calc
        _≤∑ c∈S i,bound i := Finset.sum_le_sum (hbound i hi)
        _=( (S i).card:ℝ)*bound i := by simp [nsmul_eq_mul]
        _≤_ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcount i hi) (hpos i hi)

end PathUAM.EvenGlobalCover
#print axioms PathUAM.EvenGlobalCover.weighted_cover
