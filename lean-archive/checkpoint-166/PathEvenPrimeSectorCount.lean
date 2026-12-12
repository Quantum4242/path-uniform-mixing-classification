import PathUAM.PathEvenPrimeComponentCoverage

/-! DP III §4.2: uniform canonical labels, actual sector packing,
and finite signed relation multiplicities. No injectivity of signed
sums is needed: coverage by a finite family suffices. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenPrimePairMass
open EvenParity EvenProjective EvenBlockLocalization EvenPrimePartition Localization
variable {m : ℕ}

def sectorLabels (U : Finset (Fin m)) (g : ℕ) : Finset (Fin g) := by
  classical
  exact Finset.univ.filter (fun r =>
    0<r.val ∧ 2*r.val<g ∧ half (residue (modulus m) g r.val)⊆U ∧
      ∃ c : Fin m → ℤ, residue (modulus m) g r.val⊆support m c)

theorem mem_sectorLabels (U : Finset (Fin m)) (g : ℕ) (r : Fin g) :
    r∈sectorLabels U g ↔
    0<r.val ∧ 2*r.val<g ∧ half (residue (modulus m) g r.val)⊆U ∧
      ∃ c : Fin m → ℤ, residue (modulus m) g r.val⊆support m c := by
  classical
  simp [sectorLabels]

theorem sectorLabels_pack (U : Finset (Fin m)) (p g : ℕ)
    (hp : p.Prime) (hodd : p%2=1) (hn : modulus m=g*p) :
    (sectorLabels U g).card*p≤U.card := by
  classical
  let L := sectorLabels U g
  let f (r : Fin g) := half (residue (modulus m) g r.val)
  let I := L.image f
  have hi : ∀ r∈L, ∀ t∈L, f r=f t → r=t := by
    intro r hr t ht he
    obtain ⟨hr0,hr2,_,c,hc⟩ := (mem_sectorLabels U g r).mp hr
    obtain ⟨ht0,ht2,_,d,hd⟩ := (mem_sectorLabels U g t).mp ht
    apply Fin.ext
    exact canonical_residue_unique c d p g r.val t.val hn r.isLt t.isLt
      hr0 ht0 hr2 ht2 hc hd hp he
  have hcard : I.card=L.card := Finset.card_image_of_injOn hi
  have hsub : ∀ S∈I, S⊆U := by
    intro S hS
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hS
    exact ((mem_sectorLabels U g r).mp hr).2.2.1
  have hw : ∀ S∈I, ∃ (c : Fin m → ℤ) (C : Finset (Fin (modulus m))) (r : ℕ),
      C⊆support m c ∧ r<g ∧ C=residue (modulus m) g r ∧ S=half C := by
    intro S hS
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨_,_,_,c,hc⟩ := (mem_sectorLabels U g r).mp hr
    exact ⟨c,residue (modulus m) g r.val,r.val,hc,r.isLt,rfl,rfl⟩
  have H := prime_sector_packing U I p g hp hodd hn hsub hw
  rw [hcard] at H
  exact H

def labelVec (p g A : ℕ) (hn : modulus m=g*p) (r : Fin g) : Fin m → ℤ :=
  fun i => primeUnit m p g r.val hn r.isLt i*(A:ℤ)

theorem component_label (c : Fin m → ℤ) (S U : Finset (Fin m))
    (p g A : ℕ) (hp : p.Prime) (hn : modulus m=g*p)
    (h : Component c S p A) (hS : S⊆U) :
    ∃ r∈sectorLabels U g, ∃ b : Bool,
      S=half (residue (modulus m) g r.val) ∧
      ∀ i, (if i∈S then c i else 0)=
        EvenSignedLabelCount.signed (labelVec p g A hn) r b i := by
  classical
  obtain ⟨k,r,hk,hr,K,hp',h5,h0,h2,hA,hK,hcard,habs,he,hs,hv⟩ := h
  have hg : k=g := Nat.eq_of_mul_eq_mul_right hp.pos (hk.symm.trans hn)
  subst k
  let t : Fin g := ⟨r,hr⟩
  have ht : t∈sectorLabels U g := by
    apply (mem_sectorLabels U g t).mpr
    exact ⟨h0,h2,by rw [← he]; exact hS,c,hs⟩
  rcases scalar_sign K A hK with hK'|hK'
  · refine ⟨t,ht,true,he,?_⟩
    intro i
    simpa [EvenSignedLabelCount.signed,labelVec,t,hK'] using hv i
  · refine ⟨t,ht,false,he,?_⟩
    intro i
    simpa [EvenSignedLabelCount.signed,labelVec,t,hK',Pi.neg_apply,mul_neg] using hv i

theorem single_sector_count (U : Finset (Fin m)) (p g A : ℕ)
    (hp : p.Prime) (hodd : p%2=1) (hn : modulus m=g*p)
    (R : Finset (Fin m → ℤ))
    (hR : ∀ c∈R, ∃ S, S⊆U ∧ Component c S p A ∧ (∀ i, i∉S → c i=0)) :
    R.card≤2*(U.card/p) := by
  classical
  have hcov : ∀ c∈R, ∃ r∈sectorLabels U g, ∃ b : Bool,
      c=EvenSignedLabelCount.signed (labelVec p g A hn) r b := by
    intro c hc
    obtain ⟨S,hS,hC,hzero⟩ := hR c hc
    obtain ⟨r,hr,b,_,hv⟩ := component_label c S U p g A hp hn hC hS
    refine ⟨r,hr,b,?_⟩
    funext i
    by_cases hi : i∈S
    · simpa [hi] using hv i
    · simpa [hi,hzero i hi] using hv i
  have hcount := EvenSignedLabelCount.one_count (sectorLabels U g) (labelVec p g A hn) R hcov
  have hpack := sectorLabels_pack U p g hp hodd hn
  have hle : (sectorLabels U g).card≤U.card/p :=
    (Nat.le_div_iff_mul_le hp.pos).mpr hpack
  exact hcount.trans (Nat.mul_le_mul_left 2 hle)

theorem double_sector_count (U : Finset (Fin m)) (g : ℕ)
    (hn : modulus m=g*5) (R : Finset (Fin m → ℤ))
    (hR : ∀ c∈R, ∃ S T, S⊆U ∧ T⊆U ∧ Disjoint S T ∧
      Component c S 5 1 ∧ Component c T 5 1 ∧
      (∀ i, i∉S → i∉T → c i=0)) :
    R.card≤4*((U.card/5).choose 2) := by
  classical
  have hp : Nat.Prime 5 := by decide
  have hcov : ∀ c∈R, ∃ r∈sectorLabels U g, ∃ t∈sectorLabels U g,
      r≠t ∧ ∃ b d : Bool,
      c=EvenSignedLabelCount.signed (labelVec 5 g 1 hn) r b+
        EvenSignedLabelCount.signed (labelVec 5 g 1 hn) t d := by
    intro c hc
    obtain ⟨S,T,hS,hT,hsep,hC,hD,hzero⟩ := hR c hc
    obtain ⟨r,hr,b,he,hv⟩ := component_label c S U 5 g 1 hp hn hC hS
    obtain ⟨t,ht,d,hf,hw⟩ := component_label c T U 5 g 1 hp hn hD hT
    have hne : r≠t := by
      intro h
      have hST : S=T := he.trans ((congrArg
        (fun z : Fin g => half (residue (modulus m) g z.val)) h).trans hf.symm)
      have hcard := (component_stat c S 5 1 hC).2.2.2.1
      obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<S.card by omega)
      exact (Finset.disjoint_left.mp hsep) hi (hST ▸ hi)
    exact ⟨r,hr,t,ht,hne,b,d,assemble_two c S T _ _ hsep hv hw hzero⟩
  have hcount := EvenSignedLabelCount.two_count (sectorLabels U g) (labelVec 5 g 1 hn) R hcov
  have hpack := sectorLabels_pack U 5 g hp (by decide) hn
  have hle : (sectorLabels U g).card≤U.card/5 :=
    (Nat.le_div_iff_mul_le (by decide : 0<5)).mpr hpack
  exact hcount.trans (Nat.mul_le_mul_left 4 (Nat.choose_le_choose 2 hle))

end PathUAM.EvenPrimePairMass
#print axioms PathUAM.EvenPrimePairMass.mem_sectorLabels
#print axioms PathUAM.EvenPrimePairMass.sectorLabels_pack
#print axioms PathUAM.EvenPrimePairMass.component_label
#print axioms PathUAM.EvenPrimePairMass.single_sector_count
#print axioms PathUAM.EvenPrimePairMass.double_sector_count
