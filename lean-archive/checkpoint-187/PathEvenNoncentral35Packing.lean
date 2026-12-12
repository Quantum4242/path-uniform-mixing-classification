import PathUAM.PathEvenNoncentral35PairCount

/-! DP III §4.4. Packing uses full geometric cosets, not the ten
nonzero entries of a rectangle. The full coset lies in the support
of a constant-one auxiliary vector, allowing reuse of half_card. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenNoncentral35
open EvenParity EvenProjective EvenPrimePartition EvenPrimePairMass CosetArrayTransport
variable {m : ℕ}

theorem full_residue_supported (g t : ℕ) (hn : modulus m=g*35)
    (ht : 0<t) (htg : t<g) (hne : 2*t≠g) :
    residue (modulus m) g t⊆support m (fun _ => 1) := by
  intro j hj
  have hres := (Finset.mem_filter.mp hj).2
  have h0 : j.val≠0 := by
    intro h
    rw [h,Nat.zero_mod] at hres
    omega
  have hmid : j.val≠m+1 := by
    intro h
    have h2 : 2*(m+1)=g*35 := hn
    have hge : g%2=0 := by omega
    have hh : m+1=g*17+g/2 := by omega
    rw [h,hh,Nat.add_mod] at hres
    simp [Nat.mod_eq_of_lt (show g/2<g by omega)] at hres
    omega
  obtain ⟨⟨i,b⟩,rfl⟩ := idx_surj_nonfixed m j h0 hmid
  apply (mem_support m _ _).mpr
  rw [lift_idx]
  cases b <;> norm_num

theorem full_half_card (g t : ℕ) (hn : modulus m=g*35)
    (ht : 0<t) (htg : t<g) (hne : 2*t≠g) :
    (half (residue (modulus m) g t)).card=35 := by
  have hs := full_residue_supported g t hn ht htg hne
  have hd := EvenCenterGeometry.noncentral_disjoint m (fun _ => (1:ℤ))
    (residue (modulus m) g t) hs g 35 t hn htg
    (fun j hj => (Finset.mem_filter.mp hj).2) ht hne
  rw [half_card _ _ hs hd,residue_card _ _ _ _ hn htg]

theorem canonical_half_disjoint (g t u : ℕ) (hn : modulus m=g*35)
    (ht : 0<t) (hu : 0<u) (ht2 : 2*t<g) (hu2 : 2*u<g)
    (hne : t≠u) :
    Disjoint (half (residue (modulus m) g t)) (half (residue (modulus m) g u)) := by
  have hs := full_residue_supported (m:=m) g u hn hu (by omega) (by omega)
  have hr := reflected_coset m (fun _ => (1:ℤ)) (residue (modulus m) g u)
    hs 35 g u hn (by omega) hu rfl
  apply half_disjoint
  · exact residue_disjoint _ _ _ _ hne
  · rw [hr]
    exact residue_disjoint _ _ _ _ (by omega)

theorem labels_pack (U : Finset (Fin m)) (g : ℕ) (hn : modulus m=g*35) :
    (labels U g).card*35≤U.card := by
  classical
  let L := labels U g
  let f := fun t : Fin g => half (residue (modulus m) g t.val)
  let I := L.image f
  have hL (t : Fin g) (ht : t∈L) :
      0<t.val ∧ 2*t.val<g ∧ f t⊆U :=
    (Finset.mem_filter.mp ht).2
  have hne (t : Fin g) (ht : t∈L) : (f t).Nonempty := by
    apply Finset.card_pos.mp
    have H := full_half_card g t.val hn (hL t ht).1 t.isLt (by have := (hL t ht).2.1; omega)
    change 0<(half (residue (modulus m) g t.val)).card
    omega
  have hd (t : Fin g) (ht : t∈L) (u : Fin g) (hu : u∈L) (he : t≠u) :
      Disjoint (f t) (f u) :=
    canonical_half_disjoint g t.val u.val hn (hL t ht).1 (hL u hu).1
      (hL t ht).2.1 (hL u hu).2.1 (fun h => he (Fin.ext h))
  have hi : (L.image f).card=L.card := by
    apply Finset.card_image_of_injOn
    intro t ht u hu he
    by_contra h
    obtain ⟨i,hi⟩ := hne t ht
    exact (Finset.disjoint_left.mp (hd t ht u hu h)) hi (he ▸ hi)
  have H : I.card*35≤U.card := by
    apply uniform_packing U I 35
    · intro S hS
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hS
      exact (hL t ht).2.2
    · intro S hS
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hS
      exact full_half_card g t.val hn (hL t ht).1 t.isLt (by have := (hL t ht).2.1; omega)
    · intro S hS T hT hST
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hS
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hT
      exact hd t ht u hu (fun h => hST (congrArg f h))
  change (L.image f).card*35≤U.card at H
  rwa [hi] at H

theorem noncentral_count (U : Finset (Fin m)) (g : ℕ) (hn : modulus m=g*35)
    (R : Finset (Fin m → ℤ))
    (hR : ∀ c∈R, ∃ k : pairCode g, k.1∈labels U g ∧ Encodes g hn c k) :
    R.card≤2*U.card :=
  count_from_packing U g hn R hR (labels_pack U g hn)

end PathUAM.EvenNoncentral35
#print axioms PathUAM.EvenNoncentral35.full_residue_supported
#print axioms PathUAM.EvenNoncentral35.full_half_card
#print axioms PathUAM.EvenNoncentral35.canonical_half_disjoint
#print axioms PathUAM.EvenNoncentral35.labels_pack
#print axioms PathUAM.EvenNoncentral35.noncentral_count
