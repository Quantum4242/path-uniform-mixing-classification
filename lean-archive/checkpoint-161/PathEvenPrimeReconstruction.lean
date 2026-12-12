import PathUAM.PathEvenPrimeSectorPacking
import PathUAM.PathEvenSignedLabelCount

/-! DP III §4.2. Reconstruct physical coefficients from the signed
normalization of a genuine prime coset. The representative is chosen
from the actual finite coset, not from an unproved phase convention. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenPrimePairMass
open EvenParity EvenProjective EvenBlockLocalization EvenPrimePartition Localization
variable {m : ℕ}

private theorem sign_square (k : ℕ) : (-1:ℤ)^k * (-1:ℤ)^k=1 := by
  rw [← mul_pow]
  norm_num

/-- A coefficient sign determined by geometry alone. -/
def cosetUnit (m p g r : ℕ) (hn : modulus m=g*p) (hr : r<g)
    (j : Fin (modulus m)) : ℤ :=
  if h : j.val%g=r then
    (-1)^(Classical.choose
      (CosetArrayTransport.embed_surjective_on (modulus m) g p r hn hr j h)).val
  else 0

theorem cosetUnit_on (p g r : ℕ) (hn : modulus m=g*p) (hr : r<g)
    (j : Fin (modulus m)) (hj : j.val%g=r) :
    cosetUnit m p g r hn hr j=1 ∨ cosetUnit m p g r hn hr j= -1 := by
  unfold cosetUnit
  rw [dif_pos hj]
  generalize (Classical.choose
      (CosetArrayTransport.embed_surjective_on (modulus m) g p r hn hr j hj)).val=k
  have h := sign_square k
  rcases mul_eq_zero.mp (show ((-1:ℤ)^k-1)*((-1:ℤ)^k+1)=0 by nlinarith) with h1|h2
  · left; omega
  · right; omega

theorem cosetUnit_reconstruct (c : Fin m → ℤ) (p g r : ℕ)
    (hn : modulus m=g*p) (hr : r<g) (K : ℤ)
    (hK : ∀ i : Fin p, EvenCosetTransport.coeff m c g p r hn hr i=K)
    (j : Fin (modulus m)) (hj : j.val%g=r) :
    lift m c j=cosetUnit m p g r hn hr j*K := by
  classical
  let i := Classical.choose
    (CosetArrayTransport.embed_surjective_on (modulus m) g p r hn hr j hj)
  have hi : CosetArrayTransport.embed (modulus m) g p r hn hr i=j :=
    Classical.choose_spec
      (CosetArrayTransport.embed_surjective_on (modulus m) g p r hn hr j hj)
  have h := hK i
  unfold EvenCosetTransport.coeff at h
  rw [hi] at h
  unfold cosetUnit
  rw [dif_pos hj]
  change lift m c j=(-1:ℤ)^i.val*K
  rw [← h,← mul_assoc,sign_square,one_mul]

/-- Physical unit vector of a fixed prime coset and its inverse.
The projective negative lift contributes its explicit minus sign. -/
def primeUnit (m p g r : ℕ) (hn : modulus m=g*p) (hr : r<g) : Fin m → ℤ :=
  fun i =>
    if (idx m (i,false)).val%g=r then cosetUnit m p g r hn hr (idx m (i,false))
    else if (idx m (i,true)).val%g=r then -cosetUnit m p g r hn hr (idx m (i,true))
    else 0

theorem primeUnit_reconstruct (c : Fin m → ℤ) (p g r : ℕ)
    (hn : modulus m=g*p) (hr : r<g) (K : ℤ)
    (hK : ∀ j : Fin p, EvenCosetTransport.coeff m c g p r hn hr j=K)
    (i : Fin m) :
    (if i∈half (residue (modulus m) g r) then c i else 0) =
      primeUnit m p g r hn hr i*K := by
  classical
  have hm : i∈half (residue (modulus m) g r) ↔
      (idx m (i,false)).val%g=r ∨ (idx m (i,true)).val%g=r := by
    rw [mem_half]
    simp only [residue,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [hm]
  unfold primeUnit
  by_cases hf : (idx m (i,false)).val%g=r
  · have H := cosetUnit_reconstruct c p g r hn hr K hK _ hf
    simpa only [hf,true_or,if_true,lift_idx,Bool.false_eq_true,if_false] using H
  · by_cases ht : (idx m (i,true)).val%g=r
    · have H := cosetUnit_reconstruct c p g r hn hr K hK _ ht
      simp only [lift_idx,if_true] at H
      simp only [hf,ht,false_or,if_false,if_true,neg_mul]
      omega
    · simp [hf,ht]

theorem primeUnit_scalar_abs (c : Fin m → ℤ) (C : Finset (Fin (modulus m)))
    (p g r A : ℕ) (hp : p.Prime) (hn : modulus m=g*p) (hr : r<g)
    (he : C=residue (modulus m) g r)
    (ha : ∀ j∈C,(lift m c j).natAbs=A)
    (K : ℤ) (hK : ∀ i : Fin p, EvenCosetTransport.coeff m c g p r hn hr i=K) :
    K.natAbs=A := by
  let i : Fin p := ⟨0,hp.pos⟩
  have hi : CosetArrayTransport.embed (modulus m) g p r hn hr i∈C := by
    rw [he]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      CosetArrayTransport.embed_residue _ _ _ _ hn hr i⟩
  rw [← hK i,EvenCosetTransport.coeff_abs]
  exact ha _ hi

/-- Combine two disjoint physical components without assuming that the
same prime or residue was chosen. -/
theorem assemble_two (c : Fin m → ℤ) (S T : Finset (Fin m))
    (v w : Fin m → ℤ) (hdis : Disjoint S T)
    (hv : ∀ i, (if i∈S then c i else 0)=v i)
    (hw : ∀ i, (if i∈T then c i else 0)=w i)
    (hz : ∀ i, i∉S → i∉T → c i=0) : c=v+w := by
  classical
  funext i
  rw [Pi.add_apply,← hv i,← hw i]
  by_cases hs : i∈S
  · have ht : i∉T := fun h => (Finset.disjoint_left.mp hdis) hs h
    simp [hs,ht]
  · by_cases ht : i∈T
    · simp [hs,ht]
    · simp [hs,ht,hz i hs ht]

end PathUAM.EvenPrimePairMass
#print axioms PathUAM.EvenPrimePairMass.cosetUnit_on
#print axioms PathUAM.EvenPrimePairMass.cosetUnit_reconstruct
#print axioms PathUAM.EvenPrimePairMass.primeUnit_reconstruct
#print axioms PathUAM.EvenPrimePairMass.primeUnit_scalar_abs
#print axioms PathUAM.EvenPrimePairMass.assemble_two
