import PathUAM.PathEvenNoncentral35
import PathUAM.PathEvenLargeUnits

/-! DP III §4.4: actual noncentral 35 inverse-coset pair.
The selected ten-point block exhausts one coset and the reflected
block exhausts its partner. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenNoncentral35
open EvenParity EvenProjective EvenBlockLocalization EvenMixedLocalization
open EvenCenterGeometry Localization CosetArrayTransport
open EvenLargeMixedCount
variable {m : ℕ}

def pairSupported (c : Fin m → ℤ) (g t : ℕ) : Prop :=
  ∀ i∈support m c, i.val%g=t ∨ i.val%g=g-t

theorem inverse_residue (g d t x y : ℕ) (hn : x+y=g*d)
    (ht : 0<t) (htg : t<g) (hx : x%g=t) : y%g=g-t := by
  have hg : 0<g := by omega
  have hy := Nat.mod_lt y hg
  have H : (x+y)%g=0 := by rw [hn]; simp
  rw [Nat.add_mod,hx] at H
  obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero H
  have hk1 : k=1 := by
    by_cases hz : k=0
    · simp [hz] at hk; omega
    · by_contra hne
      have h2 : 2≤k := by omega
      have hmul := Nat.mul_le_mul_left g h2
      omega
  rw [hk1,mul_one] at hk
  omega

theorem noncentral_pair (c : Fin m → ℤ) (g t : ℕ)
    (hn : modulus m=g*35) (ht : 0<t) (htg : t<g) (hne : 2*t≠g)
    (hb : OddMoments.weight c≤10)
    (C : Finset (Fin (modulus m))) (hC : C⊆support m c)
    (hbig : 10≤C.card) (hres : ∀ i∈C,i.val%g=t) :
    C.card=10 ∧ (support m c).card=20 ∧ support m c=C∪C.image (mirror m) ∧
      pairSupported c g t ∧ (∀ i∈support m c,(lift m c i).natAbs=1) := by
  classical
  let D := C.image (mirror m)
  have hm (i : Fin (modulus m)) (hi : i∈C) :
      mirror m i∈support m c := by
    apply (mem_support m c _).mpr
    rw [lift_mirror]
    exact neg_ne_zero.mpr ((mem_support m c i).mp (hC hi))
  have hD : D⊆support m c := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact hm j hj
  have hDres : ∀ i∈D,i.val%g=g-t := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact inverse_residue g 35 t _ _ ((mirror_sum m c j (hC hj)).trans hn) ht htg (hres j hj)
  have hd : Disjoint C D := by
    rw [Finset.disjoint_left]
    intro i hi hj
    have H := hres i hi
    rw [hDres i hj] at H
    omega
  have hinj : ∀ i∈C, ∀ j∈C, mirror m i=mirror m j → i=j := by
    intro i hi j hj he
    have H := mirror_sum m c i (hC hi)
    have H' := mirror_sum m c j (hC hj)
    rw [he] at H
    exact Fin.ext (by omega)
  have hcard : D.card=C.card := Finset.card_image_of_injOn hinj
  have hu : C∪D⊆support m c := Finset.union_subset hC hD
  have H := Finset.card_le_card hu
  rw [Finset.card_union_of_disjoint hd,hcard] at H
  have HS := support_card_le m c
  have hc10 : C.card=10 := by omega
  have hs20 : (support m c).card=20 := by omega
  have hUC : C∪D=support m c := by
    apply Finset.eq_of_subset_of_card_le hu
    rw [Finset.card_union_of_disjoint hd,hcard,hc10,hs20]
  have hpos : ∀ i∈support m c,1≤(lift m c i).natAbs := by
    intro i hi
    have hn := (mem_support m c i).mp hi
    omega
  have hmass : (∑ i∈support m c,(lift m c i).natAbs)≤20 := by
    rw [lift_weight]; omega
  obtain ⟨_,hunit⟩ := ConductorBridge.budget20_unit (support m c)
    (fun i => (lift m c i).natAbs) hpos hmass (by omega)
    (by rw [hs20]; decide)
  refine ⟨hc10,hs20,hUC.symm,?_,hunit⟩
  intro i hi
  rw [← hUC] at hi
  rcases Finset.mem_union.mp hi with hi|hi
  · exact Or.inl (hres i hi)
  · exact Or.inr (hDres i hi)

theorem actual_noncentral_rectangle (c : Fin m → ℤ) (g t : ℕ)
    (hn : modulus m=g*35) (ht : 0<t) (htg : t<g) (hne : 2*t≠g)
    (hb : OddMoments.weight c≤10)
    (C : Finset (Fin (modulus m))) (hC : C⊆support m c)
    (hm : MinimalZero (term m c) C) (hbig : 10≤C.card)
    (hres : ∀ i∈C,i.val%g=t)
    (h5 : ∃ i∈C, ∃ j∈C,i.val%(g*5)≠j.val%(g*5))
    (h7 : ∃ i∈C, ∃ j∈C,i.val%(g*7)≠j.val%(g*7)) :
    pairSupported c g t ∧ OddMoments.weight c=10 ∧
      (∀ i,(c i).natAbs≤1) ∧
      ∃ a : Fin 5 × Fin 7,
        EvenCosetTransport.coeff m c g 35 t hn htg=rectangle a ∨
        EvenCosetTransport.coeff m c g 35 t hn htg= -rectangle a := by
  classical
  obtain ⟨hc10,hcardS,hunion,hpair,hunit⟩ := noncentral_pair c g t hn ht htg hne hb C hC hbig hres
  let B := EvenCosetTransport.coeff m c g 35 t hn htg
  obtain ⟨S,hS,hcard,hs,hm'⟩ := selected_coset_transport c g 35 t hn htg C hC hm hres
  have hE : Function.Injective (embed (modulus m) g 35 t hn htg) :=
    embed_injective _ _ _ _ hn htg
  have hBS (i : Fin 35) : i∈S ↔ B i≠0 := by
    constructor
    · exact hs i
    · intro hi
      let j := embed (modulus m) g 35 t hn htg i
      have hmass := EvenCosetTransport.coeff_abs m c g 35 t hn htg i
      have hj : j∈support m c := (mem_support m c j).mpr (by
        change (lift m c (embed (modulus m) g 35 t hn htg i))≠0
        intro hz
        rw [hz] at hmass
        change (B i).natAbs=0 at hmass
        omega)
      have hjr : j.val%g=t := by
        change (t+g*i.val)%g=t
        simp [Nat.add_mod,Nat.mod_eq_of_lt htg]
      rw [hunion] at hj
      have hjC : j∈C := by
        rcases Finset.mem_union.mp hj with h|h
        · exact h
        · obtain ⟨k,hk,he⟩ := Finset.mem_image.mp h
          have H := inverse_residue g 35 t _ _ ((mirror_sum m c k (hC hk)).trans hn) ht htg (hres k hk)
          rw [he,hjr] at H
          omega
      rw [← hS] at hjC
      obtain ⟨l,hl,he⟩ := Finset.mem_image.mp hjC
      have he' : l=i := hE he
      simpa only [he'] using hl
  have hBunit : ∀ i∈S,(B i).natAbs=1 := by
    intro i hi
    have hj : embed (modulus m) g 35 t hn htg i∈C := by
      rw [← hS]
      exact Finset.mem_image.mpr ⟨i,hi,rfl⟩
    exact (EvenCosetTransport.coeff_abs m c g 35 t hn htg i).trans (hunit _ (hC hj))
  have hL : (∑ i, |B i|)≤10 := by
    rw [← EvenAntiTransport.cast_mass]
    have H : (∑ i : Fin 35,(B i).natAbs)=S.card := by
      rw [Finset.card_eq_sum_ones]
      calc
        _=∑ i∈S,(B i).natAbs := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro i _ hi
          have hz : B i=0 := by by_contra h; exact hi ((hBS i).mpr h)
          simp [hz]
        _=_ := Finset.sum_congr rfl hBunit
    rw [H,hcard,hc10]
    norm_num
  have hw := EvenCosetTransport.reduced_root m g 35 hn (by decide)
  have hr5 := selected_reduced g 35 t 5 hn htg C S hS h5
  have hr7 := selected_reduced g 35 t 7 hn htg C S hS h7
  have hW : OddMoments.weight c=10 := by have H := support_card_le m c; omega
  have hU (i : Fin m) : (c i).natAbs≤1 := by
    by_cases h : c i=0
    · simp [h]
    · have hi : idx m (i,false)∈support m c :=
        (mem_support m c _).mpr (by simpa [lift_idx] using h)
      have H := hunit _ hi
      simpa [lift_idx] using H.le
  exact ⟨hpair,hW,hU,mixed_rectangle B hw S hBS hm' hL hr5 hr7⟩

end PathUAM.EvenNoncentral35
#print axioms PathUAM.EvenNoncentral35.inverse_residue
#print axioms PathUAM.EvenNoncentral35.noncentral_pair
#print axioms PathUAM.EvenNoncentral35.actual_noncentral_rectangle
