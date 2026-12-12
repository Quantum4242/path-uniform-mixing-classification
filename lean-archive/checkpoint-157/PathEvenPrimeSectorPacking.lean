import PathUAM.PathEvenPrimeScalarPartition

noncomputable section
open scoped BigOperators
namespace PathUAM.EvenPrimePairMass
open EvenParity EvenProjective EvenBlockLocalization EvenPrimePartition Localization
variable {m : ℕ}

/-- Distinct residue classes of the same spacing are disjoint. -/
theorem residue_disjoint (n g r t : ℕ) (hne : r≠t) :
    Disjoint (residue n g r) (residue n g t) := by
  classical
  rw [Finset.disjoint_left]
  intro i hi hj
  exact hne ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)

/-- Same-prime physical supports from DIFFERENT relations are equal
or disjoint. This is stronger than within-partition disjointness. -/
theorem same_prime_equal_or_disjoint (c d : Fin m → ℤ)
    (C D : Finset (Fin (modulus m)))
    (hc : C⊆support m c) (hd : D⊆support m d)
    (p g r t : ℕ) (hodd : p%2=1) (hn : modulus m=g*p)
    (hr : r<g) (ht : t<g)
    (he : C=residue (modulus m) g r)
    (hf : D=residue (modulus m) g t) :
    half C=half D ∨ Disjoint (half C) (half D) := by
  classical
  obtain ⟨ht0,_⟩ := noncentral m d D hd p g t hodd hn ht hf
  have hR := reflected_coset m d D hd p g t hn ht ht0 hf
  by_cases hrt : r=t
  · left
    exact congrArg half (he.trans (by rw [hrt]; exact hf.symm))
  by_cases hrR : r=g-t
  · left
    have hCD : C=D.image (mirror m) := by rw [he,hR,hrR]
    exact (congrArg half hCD).trans (half_mirror D)
  · right
    apply half_disjoint C D
    · rw [he,hf]
      exact residue_disjoint _ _ _ _ hrt
    · rw [he,hR]
      exact residue_disjoint _ _ _ _ hrR

/-- A finite union of pairwise disjoint equal-size blocks has exactly
the sum of their sizes. -/
theorem uniform_union_card {α : Type*} [DecidableEq α]
    (I : Finset (Finset α)) (p : ℕ)
    (hcard : ∀ S∈I, S.card=p)
    (hdis : ∀ S∈I, ∀ T∈I, S≠T → Disjoint S T) :
    (I.biUnion id).card=I.card*p := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert S J hSJ ih =>
      have hS := hcard S (Finset.mem_insert_self S J)
      have hj : (J.biUnion id).card=J.card*p :=
        ih (fun T hT => hcard T (Finset.mem_insert_of_mem hT))
          (fun T hT W hW hn => hdis T (Finset.mem_insert_of_mem hT)
            W (Finset.mem_insert_of_mem hW) hn)
      have hd : Disjoint S (J.biUnion id) := by
        rw [Finset.disjoint_left]
        intro i hi hj'
        obtain ⟨T,hT,hiT⟩ := Finset.mem_biUnion.mp hj'
        have hne : S≠T := fun e => hSJ (e.symm ▸ hT)
        exact (Finset.disjoint_left.mp
          (hdis S (Finset.mem_insert_self S J) T (Finset.mem_insert_of_mem hT) hne)) hi hiT
      rw [Finset.biUnion_insert,Finset.card_union_of_disjoint hd,hS,hj,
        Finset.card_insert_of_notMem hSJ,Nat.add_mul,one_mul]
      omega

theorem uniform_packing {α : Type*} [DecidableEq α]
    (U : Finset α) (I : Finset (Finset α)) (p : ℕ)
    (hsub : ∀ S∈I, S⊆U)
    (hcard : ∀ S∈I, S.card=p)
    (hdis : ∀ S∈I, ∀ T∈I, S≠T → Disjoint S T) :
    I.card*p≤U.card := by
  classical
  have hs : I.biUnion id⊆U := by
    intro i hi
    obtain ⟨S,hS,hiS⟩ := Finset.mem_biUnion.mp hi
    exact hsub S hS hiS
  rw [← uniform_union_card I p hcard hdis]
  exact Finset.card_le_card hs

/-- Any finite family of same-prime physical supports, possibly drawn
from distinct original relations, packs in its actual parity sector U.
The parity restriction is expressed as S ⊆ U, not an assumed modulus bound. -/
theorem prime_sector_packing (U : Finset (Fin m))
    (I : Finset (Finset (Fin m))) (p g : ℕ)
    (hp : p.Prime) (hodd : p%2=1) (hn : modulus m=g*p)
    (hsub : ∀ S∈I, S⊆U)
    (hw : ∀ S∈I, ∃ (c : Fin m → ℤ) (C : Finset (Fin (modulus m))) (r : ℕ),
      C⊆support m c ∧ r<g ∧ C=residue (modulus m) g r ∧ S=half C) :
    I.card*p≤U.card := by
  classical
  apply uniform_packing U I p hsub
  · intro S hS
    obtain ⟨c,C,r,hC,hr,he,hS'⟩ := hw S hS
    obtain ⟨h0,hh⟩ := noncentral m c C hC p g r hodd hn hr he
    have hres : ∀ j∈C,j.val%g=r := by
      intro j hj
      rw [he] at hj
      exact (Finset.mem_filter.mp hj).2
    have hd := EvenCenterGeometry.noncentral_disjoint m c C hC g p r hn hr hres h0 hh
    rw [hS',half_card c C hC hd,he,residue_card _ _ _ _ hn hr]
  · intro S hS T hT hne
    obtain ⟨c,C,r,hC,hr,he,hS'⟩ := hw S hS
    obtain ⟨d,D,t,hD,ht,hf,hT'⟩ := hw T hT
    rcases same_prime_equal_or_disjoint c d C D hC hD p g r t hodd hn hr ht he hf with h|h
    · exact (hne (hS'.trans (h.trans hT'.symm))).elim
    · simpa only [hS',hT'] using h

end PathUAM.EvenPrimePairMass
#print axioms PathUAM.EvenPrimePairMass.residue_disjoint
#print axioms PathUAM.EvenPrimePairMass.same_prime_equal_or_disjoint
#print axioms PathUAM.EvenPrimePairMass.uniform_union_card
#print axioms PathUAM.EvenPrimePairMass.uniform_packing
#print axioms PathUAM.EvenPrimePairMass.prime_sector_packing
