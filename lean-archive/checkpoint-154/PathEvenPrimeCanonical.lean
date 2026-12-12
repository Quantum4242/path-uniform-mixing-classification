import PathUAM.PathEvenPrimeHistogram

noncomputable section
open scoped BigOperators
namespace PathUAM.EvenPrimePairMass
open EvenParity EvenProjective EvenBlockLocalization EvenPrimePartition Localization
variable {m : ℕ}

/-- In an even ambient modulus, an odd-prime coset has even spacing. -/
theorem even_spacing (p g : ℕ) (hodd : p%2=1)
    (hn : modulus m=g*p) : g%2=0 := by
  have H := congrArg (fun n : ℕ => n%2) hn
  have hzero : modulus m%2=0 := by
    unfold modulus
    omega
  rw [hzero,Nat.mul_mod,hodd,mul_one,Nat.mod_mod] at H
  exact H.symm

/-- A noncentral prime coset and its inverse have the same physical
support. Pick the unique side below half the even spacing. -/
theorem canonical_half (c : Fin m → ℤ) (C : Finset (Fin (modulus m)))
    (hC : C⊆support m c) (p g r : ℕ) (hodd : p%2=1)
    (hn : modulus m=g*p) (hr : r<g)
    (he : C=residue (modulus m) g r) :
    ∃ t : Fin (g/2), half C=half (residue (modulus m) g t.val) := by
  obtain ⟨h0,hcentral⟩ := noncentral m c C hC p g r hodd hn hr he
  have hg := even_spacing (m:=m) p g hodd hn
  by_cases h : r<g/2
  · exact ⟨⟨r,h⟩,congrArg half he⟩
  · have ht : g-r<g/2 := by omega
    refine ⟨⟨g-r,ht⟩,?_⟩
    rw [← reflected_coset m c C hC p g r hn hr h0 he,half_mirror]

/-- All physical supports of fixed spacing lie in one finite family. -/
def canonicalFamily (m g : ℕ) : Finset (Finset (Fin m)) :=
  (Finset.univ : Finset (Fin (g/2))).image
    (fun t => half (residue (modulus m) g t.val))

theorem canonicalFamily_card (m g : ℕ) :
    (canonicalFamily m g).card≤g/2 := by
  classical
  unfold canonicalFamily
  exact Finset.card_image_le.trans (by simp)

theorem canonicalFamily_mem (c : Fin m → ℤ) (C : Finset (Fin (modulus m)))
    (hC : C⊆support m c) (p g r : ℕ) (hodd : p%2=1)
    (hn : modulus m=g*p) (hr : r<g)
    (he : C=residue (modulus m) g r) :
    half C∈canonicalFamily m g := by
  classical
  obtain ⟨t,ht⟩ := canonical_half c C hC p g r hodd hn hr he
  exact Finset.mem_image.mpr ⟨t,Finset.mem_univ _,ht.symm⟩

theorem canonicalFamily_bound (g : ℕ) (I : Finset (Finset (Fin m)))
    (hI : I⊆canonicalFamily m g) : I.card≤g/2 :=
  (Finset.card_le_card hI).trans (canonicalFamily_card m g)

/-- The half-spacing is exactly the available number of full prime
groups at the level of the ambient half modulus. -/
theorem half_spacing_product (p g : ℕ) (hodd : p%2=1)
    (hn : modulus m=g*p) : (g/2)*p=m+1 := by
  have hg := even_spacing (m:=m) p g hodd hn
  have h : g=2*(g/2) := by omega
  have H : 2*(m+1)=g*p := hn
  calc
    (g/2)*p = m+1 := by
      have h' : g*p=2*((g/2)*p) := by
        calc
          g*p=(2*(g/2))*p := congrArg (fun x : ℕ => x*p) h
          _=2*((g/2)*p) := Nat.mul_assoc _ _ _
      omega

end PathUAM.EvenPrimePairMass
#print axioms PathUAM.EvenPrimePairMass.even_spacing
#print axioms PathUAM.EvenPrimePairMass.canonical_half
#print axioms PathUAM.EvenPrimePairMass.canonicalFamily_card
#print axioms PathUAM.EvenPrimePairMass.canonicalFamily_mem
#print axioms PathUAM.EvenPrimePairMass.canonicalFamily_bound
#print axioms PathUAM.EvenPrimePairMass.half_spacing_product
