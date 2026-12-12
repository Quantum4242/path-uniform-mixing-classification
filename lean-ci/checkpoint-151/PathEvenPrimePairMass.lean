import PathUAM.PathEvenPrimePartition
import PathUAM.PathZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZPurePrimeCoverage

/-! DP III §4.2: physical half-support statistics and the prime-coset
sign constraint. A pure block's normalized integer coefficient, not
just its magnitude, is determined by one signed scalar. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenPrimePairMass
open EvenParity EvenProjective EvenBlockLocalization EvenPrimePartition Localization
variable {m : ℕ}

def selected (C : Finset (Fin (modulus m))) : Finset (Fin m × Bool) :=
  Finset.univ.filter (fun x => idx m x∈C)

def half (C : Finset (Fin (modulus m))) : Finset (Fin m) :=
  (selected C).image Prod.fst

theorem mem_half (C : Finset (Fin (modulus m))) (i : Fin m) :
    i∈half C ↔ idx m (i,false)∈C ∨ idx m (i,true)∈C := by
  classical
  constructor
  · intro h
    obtain ⟨⟨j,b⟩,hj,hji⟩ := Finset.mem_image.mp h
    change j=i at hji
    subst j
    have hj' := (Finset.mem_filter.mp hj).2
    cases b
    · exact Or.inl hj'
    · exact Or.inr hj'
  · intro h
    rcases h with h|h
    · exact Finset.mem_image.mpr ⟨(i,false),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
    · exact Finset.mem_image.mpr ⟨(i,true),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩

theorem selected_card (c : Fin m → ℤ) (C : Finset (Fin (modulus m)))
    (hC : C⊆support m c) : (selected C).card=C.card := by
  classical
  have h : (selected C).image (idx m)=C := by
    ext j
    constructor
    · intro hj
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj
      exact (Finset.mem_filter.mp hx).2
    · intro hj
      have hs := hC hj
      obtain ⟨x,_,he⟩ := Finset.mem_image.mp hs
      exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [he]; exact hj⟩,he⟩
  rw [← h,Finset.card_image_of_injOn (fun _ _ _ _ e => idx_injective m e)]

theorem half_card (c : Fin m → ℤ) (C : Finset (Fin (modulus m)))
    (hC : C⊆support m c) (hd : Disjoint C (C.image (mirror m))) :
    (half C).card=C.card := by
  classical
  have hi : ∀ x∈selected C, ∀ y∈selected C, x.1=y.1 → x=y := by
    rintro ⟨i,b⟩ hx ⟨j,d⟩ hy he
    change i=j at he
    subst j
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    cases b <;> cases d
    · rfl
    · exfalso
      exact (Finset.disjoint_left.mp hd) hy' (Finset.mem_image.mpr ⟨_,hx',by rw [mirror_idx]; rfl⟩)
    · exfalso
      exact (Finset.disjoint_left.mp hd) hy' (Finset.mem_image.mpr ⟨_,hx',by rw [mirror_idx]; rfl⟩)
    · rfl
  rw [half,Finset.card_image_of_injOn hi,selected_card c C hC]

theorem half_coeff (c : Fin m → ℤ) (C : Finset (Fin (modulus m)))
    (A : ℕ) (ha : ∀ j∈C,(lift m c j).natAbs=A) (i : Fin m) (hi : i∈half C) :
    (c i).natAbs=A := by
  rcases (mem_half C i).mp hi with h|h
  · simpa only [lift_idx,if_false,Bool.false_eq_true] using ha _ h
  · simpa only [lift_idx,if_true,Int.natAbs_neg] using ha _ h

theorem half_mirror (C : Finset (Fin (modulus m))) : half (C.image (mirror m))=half C := by
  classical
  have hm : Function.Involutive (mirror m) := by
    intro j
    apply Fin.ext
    by_cases h0 : j.val=0
    · simp [mirror,h0]
    · have hj : j.val<modulus m := j.isLt
      have hlt : modulus m-j.val<modulus m := by omega
      have he : modulus m-(modulus m-j.val)=j.val := by omega
      change (modulus m-((modulus m-j.val)%modulus m))%modulus m=j.val
      rw [Nat.mod_eq_of_lt hlt,he,Nat.mod_eq_of_lt hj]
  have h (i : Fin m) (b : Bool) :
      idx m (i,b)∈C.image (mirror m) ↔ idx m (i,!b)∈C := by
    constructor
    · intro hi
      obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hi
      have h' := congrArg (mirror m) he
      rw [hm j,mirror_idx] at h'
      rwa [← h']
    · intro hi
      refine Finset.mem_image.mpr ⟨_,hi,?_⟩
      rw [mirror_idx]
      cases b <;> rfl
  ext i
  simp only [mem_half,h]
  change (idx m (i,true)∈C ∨ idx m (i,false)∈C) ↔ _
  exact or_comm

theorem half_disjoint (C D : Finset (Fin (modulus m)))
    (hCD : Disjoint C D) (hCR : Disjoint C (D.image (mirror m))) :
    Disjoint (half C) (half D) := by
  classical
  rw [Finset.disjoint_left]
  intro i hi hj
  rcases (mem_half C i).mp hi with a|a <;> rcases (mem_half D i).mp hj with b|b
  · exact (Finset.disjoint_left.mp hCD) a b
  · exact (Finset.disjoint_left.mp hCR) a (Finset.mem_image.mpr ⟨_,b,by rw [mirror_idx]; rfl⟩)
  · exact (Finset.disjoint_left.mp hCR) a (Finset.mem_image.mpr ⟨_,b,by rw [mirror_idx]; rfl⟩)
  · exact (Finset.disjoint_left.mp hCD) a b

theorem block_sign_scalar (c : Fin m → ℤ) (C : Finset (Fin (modulus m)))
    (p g r : ℕ) (hp : p.Prime) (hodd : p%2=1)
    (hn : modulus m=g*p) (hr : r<g)
    (hC : C=residue (modulus m) g r) (hz : (∑ j∈C,term m c j)=0) :
    ∃ A : ℤ, ∀ i : Fin p, EvenCosetTransport.coeff m c g p r hn hr i=A := by
  classical
  have hzero :
      (∑ j : Fin (modulus m), if j.val%g=r then (lift m c j:ℂ)*root m^j.val else 0)=0 := by
    rw [← Finset.sum_filter]
    change (∑ j∈residue (modulus m) g r,term m c j)=0
    rwa [← hC]
  have H := (EvenCosetTransport.coset_zero_iff m c g p r hn hr).mp hzero
  have hconst := (IsPrimitiveRoot.sum_eq_zero_iff_forall_eq_int hp
    (EvenCosetTransport.reduced_root m g p hn hodd)
    (EvenCosetTransport.coeff m c g p r hn hr)).mp H
  let i₀ : Fin p := ⟨0,hp.pos⟩
  exact ⟨_,fun i => hconst i i₀⟩

theorem block_stat (c : Fin m → ℤ) (C : Finset (Fin (modulus m)))
    (hC : C⊆support m c) (hprime : PrimeBlock m c C) :
    ∃ p A : ℕ, p.Prime ∧ 5≤p ∧ 0<A ∧ (half C).card=p ∧
      (∀ i∈half C,(c i).natAbs=A) := by
  obtain ⟨p,g,r,A,hp,h5,hodd,hn,hr,hA,hcard,he,hcoeff⟩ := hprime
  obtain ⟨h0,hh⟩ := noncentral m c C hC p g r hodd hn hr he
  have hres : ∀ i∈C,i.val%g=r := by
    intro i hi
    rw [he] at hi
    exact (Finset.mem_filter.mp hi).2
  have hd := EvenCenterGeometry.noncentral_disjoint m c C hC g p r hn hr hres h0 hh
  exact ⟨p,A,hp,h5,hA,(half_card c C hC hd).trans hcard,half_coeff c C A hcoeff⟩

-- The arithmetic possibilities of one nonempty prime-pair support.
theorem one_pair_shape (p A : ℕ) (hp : p.Prime) (h5 : 5≤p)
    (ha : 0<A) (hb : p*A≤10) :
    (p=5 ∧ A=1) ∨ (p=7 ∧ A=1) ∨ (p=5 ∧ A=2) := by
  have hp10 : p≤10 := by
    have h := Nat.mul_le_mul_left p (show 1≤A by omega)
    simp only [mul_one] at h
    omega
  have ha2 : A≤2 := by
    have h := Nat.mul_le_mul_right A h5
    omega
  interval_cases p <;> interval_cases A <;> norm_num at hp hb ⊢

theorem two_pair_shape (p q A B : ℕ) (hp : 5≤p) (hq : 5≤q)
    (ha : 0<A) (hb : 0<B) (h : p*A+q*B≤10) :
    p=5 ∧ q=5 ∧ A=1 ∧ B=1 := by
  have hpa := Nat.mul_le_mul_left p (show 1≤A by omega)
  have hqb := Nat.mul_le_mul_left q (show 1≤B by omega)
  simp only [mul_one] at hpa hqb
  have hp' : p=5 := by omega
  have hq' : q=5 := by omega
  subst p
  subst q
  omega

-- Exact statistics once the original partition has been compressed to
-- one or two disjoint physical supports. F can select weight or a count.
theorem support_stat (c : Fin m → ℤ) (S T : Finset (Fin m)) (A B : ℕ)
    (hd : Disjoint S T)
    (ha : ∀ i∈S,(c i).natAbs=A)
    (hb : ∀ i∈T,(c i).natAbs=B)
    (hz : ∀ i, i∉S → i∉T → c i=0)
    (F : ℕ → ℕ) (hF : F 0=0) :
    (∑ i : Fin m,F (c i).natAbs)=S.card*F A+T.card*F B := by
  classical
  have hsub : S∪T⊆(Finset.univ : Finset (Fin m)) := Finset.subset_univ _
  calc
    _ = ∑ i∈S∪T,F (c i).natAbs := by
      symm
      apply Finset.sum_subset hsub
      intro i _ hi
      have hS : i∉S := fun h => hi (Finset.mem_union_left T h)
      have hT : i∉T := fun h => hi (Finset.mem_union_right S h)
      simp [hz i hS hT,hF]
    _ = (∑ i∈S,F (c i).natAbs)+(∑ i∈T,F (c i).natAbs) := Finset.sum_union hd
    _ = _ := by
      have hS : (∑ i∈S,F (c i).natAbs)=∑ _i∈S,F A :=
        Finset.sum_congr rfl (fun i hi => congrArg F (ha i hi))
      have hT : (∑ i∈T,F (c i).natAbs)=∑ _i∈T,F B :=
        Finset.sum_congr rfl (fun i hi => congrArg F (hb i hi))
      rw [hS,hT]
      simp [nsmul_eq_mul]

end PathUAM.EvenPrimePairMass
#print axioms PathUAM.EvenPrimePairMass.mem_half
#print axioms PathUAM.EvenPrimePairMass.selected_card
#print axioms PathUAM.EvenPrimePairMass.half_card
#print axioms PathUAM.EvenPrimePairMass.half_coeff
#print axioms PathUAM.EvenPrimePairMass.half_mirror
#print axioms PathUAM.EvenPrimePairMass.half_disjoint
#print axioms PathUAM.EvenPrimePairMass.block_sign_scalar
#print axioms PathUAM.EvenPrimePairMass.block_stat
#print axioms PathUAM.EvenPrimePairMass.one_pair_shape
#print axioms PathUAM.EvenPrimePairMass.two_pair_shape
#print axioms PathUAM.EvenPrimePairMass.support_stat
