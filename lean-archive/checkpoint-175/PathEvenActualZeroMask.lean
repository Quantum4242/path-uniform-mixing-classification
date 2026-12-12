import PathUAM.PathEvenLargePhysicalCount

/-! DP III §4.3: actual zero-residue mixed coset classification.
The selected reduced block is transported with its genuine minimality
and reduction witnesses, not an assumption that the full array is minimal. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenLargeMixedCount
open EvenParity EvenProjective EvenBlockLocalization EvenMixedLocalization
open Localization CosetArrayTransport Conductor385Closure
local instance (n : ℕ) : NeZero (2*n+1) := ⟨by omega⟩
local instance (r s : ℕ) : NeZero ((2*r+1)*(2*s+1)) :=
  ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
variable {m : ℕ}

theorem full_coset_mass (c : Fin m → ℤ) (g d t : ℕ)
    (hn : modulus m=g*d) (ht : t<g) (hs : allIn c g t) :
    (∑ i, (EvenCosetTransport.coeff m c g d t hn ht i).natAbs)=2*OddMoments.weight c := by
  classical
  rw [EvenCosetTransport.coset_mass,← lift_weight m c]
  symm
  calc
    (∑ j∈support m c,(lift m c j).natAbs) =
        ∑ j∈support m c, if j.val%g=t then (lift m c j).natAbs else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [hs j hj]
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have hzero : lift m c j=0 := by
        by_contra h
        exact hj ((mem_support m c j).mpr h)
      simp [hzero]

theorem zero_coset_sym (c : Fin m → ℤ) (g d : ℕ) [NeZero d]
    (hn : modulus m=g*d) (hg : 0<g) (hodd : d%2=1) :
    ∀ i : Fin d, EvenCosetTransport.coeff m c g d 0 hn hg (reflect d i)=
      EvenCosetTransport.coeff m c g d 0 hn hg i := by
  intro i
  by_cases hi : i.val=0
  · have he : i=0 := Fin.ext hi
    subst i
    have hz : reflect d (0 : Fin d)=0 := by apply Fin.ext; simp [reflect]
    rw [hz]
  · have hsum : i.val+(reflect d i).val=d := by
      change i.val+(d-i.val)%d=d
      rw [Nat.mod_eq_of_lt (show d-i.val<d by omega)]
      omega
    exact EvenCosetTransport.central_zero_symm m c g d hn hg hodd i _ hsum

/-- The reduction witnesses in the ambient modulus imply reduction
witnesses on the preimage of the block under the coset embedding. -/
theorem selected_reduced (g d t p : ℕ) (hn : modulus m=g*d) (ht : t<g)
    (C : Finset (Fin (modulus m))) (S : Finset (Fin d))
    (hS : S.image (embed (modulus m) g d t hn ht)=C)
    (hred : ∃ i∈C, ∃ j∈C, i.val%(g*p)≠j.val%(g*p)) :
    ∃ i∈S, ∃ j∈S, i.val%p≠j.val%p := by
  obtain ⟨i,hi,j,hj,hne⟩ := hred
  rw [← hS] at hi hj
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hj
  refine ⟨u,hu,v,hv,?_⟩
  intro he
  apply hne
  have H : u.val ≡ v.val [MOD p] := he
  have H' := H.mul_left g
  have H'' := H'.add_left t
  exact H''

/-- For an actual short relation with a genuinely reduced selected
large mixed block in the origin coset, the entire physical relation
has one of the six unit-mask signatures. -/
theorem actual_zero_mask (c : Fin m → ℤ) (g r s : ℕ)
    (hn : modulus m=g*((2*r+1)*(2*s+1))) (hg : 0<g)
    (hp : (2*r+1).Prime) (hq : (2*s+1).Prime)
    (hc : (2*r+1).Coprime (2*s+1))
    (hC : CentralMixed.Conductors r s)
    (hb : OddMoments.weight c≤10) (hz : Phase.freq (energy m) c=0)
    (hall : allIn c g 0)
    (C : Finset (Fin (modulus m))) (hsub : C⊆support m c)
    (hm : MinimalZero (term m c) C)
    (hredp : ∃ i∈C, ∃ j∈C, i.val%(g*(2*r+1))≠j.val%(g*(2*r+1)))
    (hredq : ∃ i∈C, ∃ j∈C, i.val%(g*(2*s+1))≠j.val%(g*(2*s+1))) :
    ∃ L : Finset (Fin r) × Finset (Fin s),
      CentralMixed.Inventory r s L.1.card L.2.card ∧
      (OddMoments.weight c:ℤ)=CentralMixed.baseline r s L.1.card L.2.card ∧
      (EvenCosetTransport.coeff m c g ((2*r+1)*(2*s+1)) 0 hn hg=maskArray r s L ∨
       EvenCosetTransport.coeff m c g ((2*r+1)*(2*s+1)) 0 hn hg= -maskArray r s L) := by
  classical
  let d := (2*r+1)*(2*s+1)
  let B := EvenCosetTransport.coeff m c g d 0 hn hg
  have hodd : d%2=1 := by dsimp [d]; simp [Nat.mul_mod, Nat.add_mod]
  have hw := EvenCosetTransport.reduced_root m g d hn hodd
  have hlocal : (∑ j : Fin (modulus m), if j.val%g=0 then term m c j else 0)=0 := by
    have hfull : (∑ j∈support m c, term m c j)=0 := (lift_relation_iff m c).mpr hz
    have he : (∑ j∈support m c, term m c j)=
        ∑ j : Fin (modulus m), if j.val%g=0 then term m c j else 0 := by
      calc
        _ = ∑ j∈support m c, if j.val%g=0 then term m c j else 0 := by
          apply Finset.sum_congr rfl
          intro j hj
          simp [hall j hj]
        _ = _ := by
          apply Finset.sum_subset (Finset.subset_univ _)
          intro j _ hj
          have hzero : lift m c j=0 := by
            by_contra h
            exact hj ((mem_support m c j).mpr h)
          simp [term,hzero]
    exact he.symm.trans hfull
  have hzB : (∑ i, (B i:ℂ)* (-(root m)^g)^i.val)=0 :=
    (EvenCosetTransport.coset_zero_iff m c g d 0 hn hg).mp hlocal
  have h0 : B 0=0 := EvenCosetTransport.central_zero_fixed m c g d hn hg 0 rfl
  have hsym := zero_coset_sym c g d hn hg hodd
  have hmass : (∑ i, |B i|)=2*(OddMoments.weight c:ℤ) := by
    rw [← EvenAntiTransport.cast_mass]
    exact_mod_cast full_coset_mass c g d 0 hn hg hall
  obtain ⟨S,hS,hcard,hs,hm'⟩ := selected_coset_transport c g d 0 hn hg C hsub hm
    (fun j hj => hall j (hsub hj))
  have hrp := selected_reduced g d 0 (2*r+1) hn hg C S hS hredp
  have hrq := selected_reduced g d 0 (2*s+1) hn hg C S hS hredq
  obtain ⟨L,K,hK,hI,hW,hrec⟩ := selected_sym_mask r s B hp hq hc hw hzB h0 hsym hC
    (by rw [hmass]; exact_mod_cast (show 2*OddMoments.weight c≤20 by omega))
    S hs hm' hrp hrq
  refine ⟨L,hI,by omega,?_⟩
  rcases hK with h|h
  · left; funext i; simpa [h] using hrec i
  · right; funext i; simpa [h,Pi.neg_apply] using hrec i

end PathUAM.EvenLargeMixedCount
#print axioms PathUAM.EvenLargeMixedCount.full_coset_mass
#print axioms PathUAM.EvenLargeMixedCount.zero_coset_sym
#print axioms PathUAM.EvenLargeMixedCount.selected_reduced
#print axioms PathUAM.EvenLargeMixedCount.actual_zero_mask
