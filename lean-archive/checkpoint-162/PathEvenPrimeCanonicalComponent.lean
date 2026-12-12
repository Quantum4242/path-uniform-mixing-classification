import PathUAM.PathEvenPrimeReconstruction

/-! DP III §4.2: canonical representatives of physical prime components,
retaining the genuine vanishing proof on the chosen side of the pair. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenPrimePairMass
open EvenParity EvenProjective EvenBlockLocalization EvenPrimePartition Localization
variable {m : ℕ}

theorem canonical_zero_block (c : Fin m → ℤ)
    (B : Finset (Finset (Fin (modulus m))))
    (hB : ∀ C∈B, C⊆support m c ∧ PrimeBlock m c C ∧ MinimalZero (term m c) C)
    (hR : ∀ C∈B, C.image (mirror m)∈B ∧ C.image (mirror m)≠C)
    (C : Finset (Fin (modulus m))) (hC : C∈B) :
    ∃ (p g r A : ℕ) (hn : modulus m=g*p) (hr : r<g),
      p.Prime ∧ 5≤p ∧ p%2=1 ∧ 0<r ∧ 2*r<g ∧ 0<A ∧
      (half C).card=p ∧
      (∀ i∈half C,(c i).natAbs=A) ∧
      half C=half (residue (modulus m) g r) ∧
      residue (modulus m) g r∈B ∧
      (∑ j∈residue (modulus m) g r,term m c j)=0 := by
  classical
  obtain ⟨hCS,hpblock,hm⟩ := hB C hC
  obtain ⟨p,g,r,A,hp,h5,hodd,hn,hr,hA,hcard,he,ha⟩ := hpblock
  obtain ⟨h0,hh⟩ := noncentral m c C hCS p g r hodd hn hr he
  have hres : ∀ j∈C,j.val%g=r := by
    intro j hj
    rw [he] at hj
    exact (Finset.mem_filter.mp hj).2
  have hd := EvenCenterGeometry.noncentral_disjoint m c C hCS g p r hn hr hres h0 hh
  have hhalf : (half C).card=p := (half_card c C hCS hd).trans hcard
  have hcoef := half_coeff c C A ha
  by_cases h : 2*r<g
  · refine ⟨p,g,r,A,hn,hr,hp,h5,hodd,by omega,h,hA,hhalf,hcoef,congrArg half he,?_,?_⟩
    · rw [← he]; exact hC
    · rw [← he]; exact hm.2.1
  · have ht : g-r<g := by omega
    have hcanon := reflected_coset m c C hCS p g r hn hr h0 he
    have hmem : residue (modulus m) g (g-r)∈B := by
      rw [← hcanon]
      exact (hR C hC).1
    refine ⟨p,g,g-r,A,hn,ht,hp,h5,hodd,by omega,by omega,hA,hhalf,hcoef,?_,hmem,?_⟩
    · rw [← hcanon,half_mirror]
    · exact (hB _ hmem).2.2.2.1

/-- A canonical physical support has a geometry-only unit vector and
one scalar of precisely the coefficient magnitude. -/
theorem canonical_component (c : Fin m → ℤ)
    (B : Finset (Finset (Fin (modulus m))))
    (hB : ∀ C∈B, C⊆support m c ∧ PrimeBlock m c C ∧ MinimalZero (term m c) C)
    (hR : ∀ C∈B, C.image (mirror m)∈B ∧ C.image (mirror m)≠C)
    (S : Finset (Fin m)) (hS : S∈B.image half) :
    ∃ (p g r A : ℕ) (hn : modulus m=g*p) (hr : r<g) (K : ℤ),
      p.Prime ∧ 5≤p ∧ 0<r ∧ 2*r<g ∧ 0<A ∧ K.natAbs=A ∧
      S.card=p ∧ (∀ i∈S,(c i).natAbs=A) ∧
      S=half (residue (modulus m) g r) ∧
      residue (modulus m) g r⊆support m c ∧
      (∀ i, (if i∈S then c i else 0)=primeUnit m p g r hn hr i*K) := by
  classical
  obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hS
  obtain ⟨p,g,r,A,hn,hr,hp,h5,hodd,h0,h2,hA,hcard,hcoef,he,hmem,hzero⟩ :=
    canonical_zero_block c B hB hR C hC
  obtain ⟨K,hK⟩ := block_sign_scalar c (residue (modulus m) g r) p g r hp hodd hn hr rfl hzero
  have hsub := (hB _ hmem).1
  have habs : ∀ j∈residue (modulus m) g r,(lift m c j).natAbs=A := by
    intro j hj
    obtain ⟨⟨i,b⟩,_,rfl⟩ := Finset.mem_image.mp (hsub hj)
    have hi : i∈half C := by
      rw [he,mem_half]
      cases b
      · exact Or.inl hj
      · exact Or.inr hj
    cases b <;> simpa [lift_idx] using hcoef i hi
  have hKA := primeUnit_scalar_abs c (residue (modulus m) g r) p g r A hp hn hr rfl habs K hK
  refine ⟨p,g,r,A,hn,hr,K,hp,h5,h0,h2,hA,hKA,hcard,hcoef,he,hsub,?_⟩
  intro i
  rw [he]
  exact primeUnit_reconstruct c p g r hn hr K hK i

/-- A nonzero integer of fixed natural magnitude admits exactly the two
usual signed labels. This bridge removes the remaining scalar parameter. -/
theorem scalar_sign (K : ℤ) (A : ℕ) (h : K.natAbs=A) :
    K=(A:ℤ) ∨ K= -(A:ℤ) := by
  by_cases hk : 0≤K
  · left
    exact (Int.natAbs_of_nonneg hk).symm.trans (congrArg (fun x : ℕ => (x:ℤ)) h)
  · right
    have he := Int.ofNat_natAbs_of_nonpos (by omega : K≤0)
    rw [h] at he
    omega

/-- The canonical residue on the short side is unique once the physical
support is fixed. -/
theorem canonical_residue_unique (c d : Fin m → ℤ) (p g r t : ℕ)
    (hn : modulus m=g*p) (hr : r<g) (ht : t<g)
    (h0 : 0<r) (h1 : 0<t) (h2 : 2*r<g) (h3 : 2*t<g)
    (hc : residue (modulus m) g r⊆support m c)
    (hd : residue (modulus m) g t⊆support m d)
    (hp : p.Prime)
    (he : half (residue (modulus m) g r)=half (residue (modulus m) g t)) :
    r=t := by
  classical
  by_contra hne
  have hR := reflected_coset m d (residue (modulus m) g t) hd p g t hn ht
    (by omega) rfl
  have hsep := half_disjoint (residue (modulus m) g r) (residue (modulus m) g t)
    (residue_disjoint _ _ _ _ hne)
    (by rw [hR]; exact residue_disjoint _ _ _ _ (by omega))
  have i : Fin p := ⟨0,hp.pos⟩
  have hj : CosetArrayTransport.embed (modulus m) g p r hn hr i∈residue (modulus m) g r :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,CosetArrayTransport.embed_residue _ _ _ _ hn hr i⟩
  obtain ⟨⟨k,b⟩,_,hk⟩ := Finset.mem_image.mp (hc hj)
  have hmem : k∈half (residue (modulus m) g r) := by
    apply (mem_half _ k).mpr
    rw [← hk] at hj
    cases b
    · exact Or.inl hj
    · exact Or.inr hj
  exact (Finset.disjoint_left.mp hsep) hmem (he ▸ hmem)

end PathUAM.EvenPrimePairMass
#print axioms PathUAM.EvenPrimePairMass.canonical_zero_block
#print axioms PathUAM.EvenPrimePairMass.canonical_component
#print axioms PathUAM.EvenPrimePairMass.scalar_sign
#print axioms PathUAM.EvenPrimePairMass.canonical_residue_unique
