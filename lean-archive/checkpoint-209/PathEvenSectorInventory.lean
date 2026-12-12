import PathUAM.PathEvenActualInventory

/-! DP III §5. Transport the actual relation inventory from physical
coordinates to a parity group. Zero extension is injective and preserves
all nonzero-bin statistics, frequency and relation cardinalities. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenGlobalCover
open EvenParity EvenProjective EvenCentral35 EvenPrimePairMass EvenBlockLocalization
variable {m n : ℕ}

def extend (e : Fin n ↪ Fin m) (c : Fin n → ℤ) (j : Fin m) : ℤ :=
  if h : ∃ i, e i=j then c (Classical.choose h) else 0

theorem extend_apply (e : Fin n ↪ Fin m) (c : Fin n → ℤ) (i : Fin n) :
    extend e c (e i)=c i := by
  classical
  have h : ∃ k,e k=e i := ⟨i,rfl⟩
  rw [extend,dif_pos h]
  congr 1
  exact e.injective (Classical.choose_spec h)

theorem extend_outside (e : Fin n ↪ Fin m) (c : Fin n → ℤ) (j : Fin m)
    (h : ¬ ∃ i,e i=j) : extend e c j=0 := by
  simp [extend,h]

theorem extend_injective (e : Fin n ↪ Fin m) : Function.Injective (extend e) := by
  intro c d h
  funext i
  have H := congrFun h (e i)
  simpa only [extend_apply] using H

def sector (e : Fin n ↪ Fin m) : Finset (Fin m) := Finset.univ.map e

theorem sector_card (e : Fin n ↪ Fin m) : (sector e).card=n := by
  simp [sector]

theorem extend_supported (e : Fin n ↪ Fin m) (c : Fin n → ℤ) (j : Fin m)
    (h : extend e c j≠0) : j∈sector e := by
  classical
  by_contra hn
  apply h
  apply extend_outside
  rintro ⟨i,rfl⟩
  exact hn (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)

theorem extend_sum {G : Type*} [AddCommMonoid G]
    (e : Fin n ↪ Fin m) (c : Fin n → ℤ) (f : Fin m → ℤ → G)
    (h0 : ∀ j,f j 0=0) :
    (∑ j : Fin m,f j (extend e c j))=∑ i : Fin n,f (e i) (c i) := by
  classical
  calc
    _ = ∑ j∈sector e,f j (extend e c j) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have hz : extend e c j=0 := by
        by_contra hn
        exact hj (extend_supported e c j hn)
      rw [hz,h0]
    _ = _ := by
      rw [sector,Finset.sum_map]
      apply Finset.sum_congr rfl
      intro i _
      rw [extend_apply]

theorem extend_weight (e : Fin n ↪ Fin m) (c : Fin n → ℤ) :
    OddMoments.weight (extend e c)=OddMoments.weight c := by
  exact extend_sum e c (fun _ z => z.natAbs) (by intro; rfl)

theorem extend_occupied (e : Fin n ↪ Fin m) (c : Fin n → ℤ) :
    EvenPrimePairMass.occupied (extend e c)=EvenPrimePairMass.occupied c := by
  exact extend_sum e c (fun _ z => if z.natAbs=0 then (0:ℕ) else 1) (by intro; rfl)

theorem extend_freq (e : Fin n ↪ Fin m) (c : Fin n → ℤ) :
    Phase.freq (energy m) (extend e c)=Phase.freq (fun i => energy m (e i)) c := by
  exact extend_sum e c (fun j z => (z:ℝ)*energy m j) (by intro; simp)

theorem extend_parity (e : Fin n ↪ Fin m) (b : ℕ)
    (he : ∀ i,(e i).val.succ%2=b) (c : Fin n → ℤ)
    (j : Fin (modulus m)) (hj : j∈support m (extend e c)) : j.val%2=b := by
  classical
  have h : lift m (extend e c) j≠0 := (mem_support m _ j).mp hj
  have h0 : j.val≠0 := fun h' => h (lift_fixed m _ j (Or.inl h'))
  have hh : j.val≠m+1 := fun h' => h (lift_fixed m _ j (Or.inr h'))
  obtain ⟨⟨i,t⟩,rfl⟩ := idx_surj_nonfixed m j h0 hh
  have hi : extend e c i≠0 := by
    intro h'
    apply h
    rw [lift_idx,h']
    cases t <;> simp
  obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp (extend_supported e c i hi)
  rw [idx_parity]
  exact he k

theorem extend_signature (e : Fin n ↪ Fin m) (c : Fin n → ℤ) :
    physicalSignature (extend e c)=physicalSignature c :=
  Prod.ext (extend_weight e c) (extend_occupied e c)

/-- The restriction to a complete parity sector has the actual seven
pattern inventory. The dimension in the multiplicity formula is the
restricted dimension, not the full positive-mode dimension. -/
theorem sector_inventory (e : Fin n ↪ Fin m) (b : ℕ)
    (he : ∀ i,(e i).val.succ%2=b)
    (hcomplete : ∀ j : Fin m,(j.val+1)%2=b → j∈sector e)
    (h3 : ¬3∣modulus m) (hn : 35≤n)
    (R : Finset (Fin n → ℤ))
    (hR : ∀ c∈R,OddMoments.weight c≤10 ∧
      Phase.freq (fun i => energy m (e i)) c=0 ∧ c≠0) :
    ∃ classify : (Fin n → ℤ) → Fin 7,
      (∀ c∈R,physicalSignature c=sig (classify c) ∧ ∀ i,(c i).natAbs≤cap (classify c)) ∧
      ∀ p : Fin 7,((R.filter (fun c => classify c=p)).card:ℝ)≤
        EvenEnvelope.multiplicity (n:ℝ) p := by
  classical
  let S := R.image (extend e)
  have hS : ∀ d∈S,(∀ i,d i≠0 → i∈sector e) ∧ OddMoments.weight d≤10 ∧
      Phase.freq (energy m) d=0 ∧ (∀ i∈support m d,i.val%2=b) ∧ ∃ i,d i≠0 := by
    intro d hd
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hw,hz,hne⟩ := hR c hc
    refine ⟨extend_supported e c,by rwa [extend_weight],by rwa [extend_freq],
      extend_parity e b he c,?_⟩
    by_contra! H
    apply hne
    funext i
    simpa only [extend_apply,Pi.zero_apply] using H (e i)
  obtain ⟨J,hJ,hcard⟩ := actual_inventory (sector e) b hcomplete S h3
    (by rwa [sector_card]) hS
  refine ⟨fun c => J (extend e c),?_,?_⟩
  · intro c hc
    have H := hJ (extend e c) (Finset.mem_image.mpr ⟨c,hc,rfl⟩)
    refine ⟨(extend_signature e c).symm.trans H.1,?_⟩
    intro i
    simpa only [extend_apply] using H.2 (e i)
  · intro p
    have hsub : (R.filter (fun c => J (extend e c)=p)).image (extend e)⊆
        S.filter (fun d => J d=p) := by
      intro d hd
      obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨hc',hp⟩ := Finset.mem_filter.mp hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨c,hc',rfl⟩,hp⟩
    have H := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn (fun _ _ _ _ heq => extend_injective e heq)] at H
    have H' : ((R.filter (fun c => J (extend e c)=p)).card:ℝ)≤
        ((S.filter (fun d => J d=p)).card:ℝ) := by exact_mod_cast H
    have h := H'.trans (hcard p)
    rwa [sector_card] at h

/-- No nonzero relation of weight at most four on any restricted sector. -/
theorem sector_no_short_four (e : Fin n ↪ Fin m) (h3 : ¬3∣modulus m)
    (c : Fin n → ℤ) (hw : OddMoments.weight c≤4)
    (hz : Phase.freq (fun i => energy m (e i)) c=0) : c=0 := by
  have H := no_relation_le_four m (extend e c) h3
    (by rwa [extend_weight]) (by rwa [extend_freq])
  funext i
  have h := congrFun H (e i)
  simpa only [extend_apply,Pi.zero_apply] using h

end PathUAM.EvenGlobalCover
#print axioms PathUAM.EvenGlobalCover.extend_apply
#print axioms PathUAM.EvenGlobalCover.extend_outside
#print axioms PathUAM.EvenGlobalCover.extend_injective
#print axioms PathUAM.EvenGlobalCover.sector_card
#print axioms PathUAM.EvenGlobalCover.extend_supported
#print axioms PathUAM.EvenGlobalCover.extend_sum
#print axioms PathUAM.EvenGlobalCover.extend_weight
#print axioms PathUAM.EvenGlobalCover.extend_occupied
#print axioms PathUAM.EvenGlobalCover.extend_freq
#print axioms PathUAM.EvenGlobalCover.extend_parity
#print axioms PathUAM.EvenGlobalCover.extend_signature
#print axioms PathUAM.EvenGlobalCover.sector_inventory
#print axioms PathUAM.EvenGlobalCover.sector_no_short_four
