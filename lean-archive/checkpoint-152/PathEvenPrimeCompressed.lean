import PathUAM.PathEvenPrimePairMass

noncomputable section
open scoped BigOperators
namespace PathUAM.EvenPrimePairMass
open EvenParity EvenProjective EvenBlockLocalization EvenPrimePartition Localization
variable {m : ℕ}

-- Distinct physical supports from a reflected partition are disjoint.
theorem partition_half_disjoint
    (B : Finset (Finset (Fin (modulus m))))
    (hd : ∀ C∈B, ∀ D∈B, C≠D → Disjoint C D)
    (hr : ∀ C∈B, C.image (mirror m)∈B ∧ C.image (mirror m)≠C)
    (C D : Finset (Fin (modulus m))) (hC : C∈B) (hD : D∈B)
    (hne : half C ≠ half D) : Disjoint (half C) (half D) := by
  classical
  have hCD : C≠D := fun e => hne (congrArg half e)
  have hCR : C≠D.image (mirror m) := by
    intro e
    exact hne ((congrArg half e).trans (half_mirror D))
  exact half_disjoint C D (hd C hC D hD hCD)
    (hd C hC _ (hr D hD).1 hCR)

-- Physical support is covered by the compressed partition.
theorem partition_half_cover (c : Fin m → ℤ)
    (B : Finset (Finset (Fin (modulus m))))
    (hc : ∀ j∈support m c, ∃ C∈B, j∈C)
    (i : Fin m) (hi : c i≠0) :
    ∃ C∈B, i∈half C := by
  classical
  have hj : idx m (i,false)∈support m c := by
    apply (mem_support m c _).mpr
    simpa only [lift_idx,if_false,Bool.false_eq_true] using hi
  obtain ⟨C,hC,hjC⟩ := hc _ hj
  exact ⟨C,hC,(mem_half C i).mpr (Or.inl hjC)⟩

-- Every distinct physical block in the compressed partition retains
-- the exact prime size and its positive coefficient magnitude.
theorem compressed_block_stat (c : Fin m → ℤ)
    (B : Finset (Finset (Fin (modulus m))))
    (hb : ∀ C∈B, C⊆support m c ∧ PrimeBlock m c C)
    (S : Finset (Fin m)) (hS : S∈B.image half) :
    ∃ p A : ℕ, p.Prime ∧ 5≤p ∧ 0<A ∧ S.card=p ∧
      (∀ i∈S,(c i).natAbs=A) := by
  classical
  obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hS
  exact block_stat c C (hb C hC).1 (hb C hC).2

theorem compressed_disjoint
    (B : Finset (Finset (Fin (modulus m))))
    (hd : ∀ C∈B, ∀ D∈B, C≠D → Disjoint C D)
    (hr : ∀ C∈B, C.image (mirror m)∈B ∧ C.image (mirror m)≠C)
    (S T : Finset (Fin m)) (hS : S∈B.image half)
    (hT : T∈B.image half) (hne : S≠T) : Disjoint S T := by
  classical
  obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hS
  obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hT
  exact partition_half_disjoint B hd hr C D hC hD hne

-- Three distinct compressed supports would force six distinct original
-- blocks, contradicting the four-block budget.
theorem compressed_card_le_two
    (B : Finset (Finset (Fin (modulus m)))) (hb : B.card≤4)
    (hr : ∀ C∈B, C.image (mirror m)∈B ∧ C.image (mirror m)≠C) :
    (B.image half).card≤2 := by
  classical
  let I := B.image half
  have hf (S : Finset (Fin m)) (hS : S∈I) :
      2≤(B.filter (fun C => half C=S)).card := by
    obtain ⟨C,hC,hCS⟩ := Finset.mem_image.mp hS
    have hR := hr C hC
    have ha : C∈B.filter (fun D => half D=S) :=
      Finset.mem_filter.mpr ⟨hC,hCS⟩
    have hc : C.image (mirror m)∈B.filter (fun D => half D=S) :=
      Finset.mem_filter.mpr ⟨hR.1,(half_mirror C).trans hCS⟩
    have hsub : {C,C.image (mirror m)} ⊆ B.filter (fun D => half D=S) := by
      intro D hD
      simp only [Finset.mem_insert,Finset.mem_singleton] at hD
      rcases hD with rfl|rfl
      · exact ha
      · exact hc
    have H := Finset.card_le_card hsub
    simpa [hR.2.symm] using H
  have hs : (∑ S∈I, (2:ℕ)) ≤ ∑ S∈I,(B.filter (fun C => half C=S)).card :=
    Finset.sum_le_sum hf
  have he : ∑ S∈I,(B.filter (fun C => half C=S)).card = B.card := by
    classical
    simp only [Finset.card_eq_sum_ones]
    exact Finset.sum_fiberwise_of_maps_to (fun C hC => Finset.mem_image.mpr ⟨C,hC,rfl⟩) (fun _ => (1:ℕ))
  rw [he] at hs
  simp only [Finset.sum_const,nsmul_eq_mul] at hs
  change I.card≤2
  omega

end PathUAM.EvenPrimePairMass
#print axioms PathUAM.EvenPrimePairMass.partition_half_disjoint
#print axioms PathUAM.EvenPrimePairMass.partition_half_cover
#print axioms PathUAM.EvenPrimePairMass.compressed_block_stat
#print axioms PathUAM.EvenPrimePairMass.compressed_disjoint
#print axioms PathUAM.EvenPrimePairMass.compressed_card_le_two
