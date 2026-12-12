import PathUAM.PathEvenNoncentral35Packing

/-! DP III §4.4. Canonical orientation and sector coverage for the
actual noncentral 35 relation. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenNoncentral35
open EvenParity EvenProjective EvenPrimePartition EvenPrimePairMass CosetArrayTransport
open EvenBlockLocalization Localization Conductor385Closure
variable {m : ℕ}

def reverse35 (i : Fin 35) : Fin 35 := ⟨34-i.val,by omega⟩

theorem rectangle_residues (a : Fin 5 × Fin 7) (i : Fin 35) :
    rectangle a i =
      (if i.val%5=(7*a.1.val)%5 then 1 else 0) -
      (if i.val%7=(5*a.2.val)%7 then 1 else 0) := by
  let E := Equiv.ofBijective _ (ResidueCoordinates.index_bijective 5 7 (by decide))
  obtain ⟨⟨x,y⟩,rfl⟩ := E.surjective i
  unfold rectangle
  change (if (E.symm (E (x,y))).1=a.1 then 1 else 0) -
    (if (E.symm (E (x,y))).2=a.2 then 1 else 0) = _
  rw [Equiv.symm_apply_apply]
  change (if x=a.1 then 1 else 0)-(if y=a.2 then 1 else 0) =
    (if ((7*x.val+5*y.val)%35)%5=(7*a.1.val)%5 then 1 else 0)-
    (if ((7*x.val+5*y.val)%35)%7=(5*a.2.val)%7 then 1 else 0)
  rw [Nat.mod_mod_of_dvd _ (by decide : 5∣35),Nat.mod_mod_of_dvd _ (by decide : 7∣35)]
  have hx : ((7*x.val+5*y.val)%5=(7*a.1.val)%5) ↔ x=a.1 := by
    constructor
    · intro h; apply Fin.ext; omega
    · intro h; rw [h]; omega
  have hy : ((7*x.val+5*y.val)%7=(5*a.2.val)%7) ↔ y=a.2 := by
    constructor
    · intro h; apply Fin.ext; omega
    · intro h; rw [h]; omega
  simp only [hx,hy]

theorem reflected_rectangle (a : Fin 5 × Fin 7) :
    ∃ b : Fin 5 × Fin 7, ∀ i, rectangle a (reverse35 i)=rectangle b i := by
  let b : Fin 5 × Fin 7 := (⟨(7-a.1.val)%5,by omega⟩,⟨(11-a.2.val)%7,by omega⟩)
  refine ⟨b,?_⟩
  intro i
  rw [rectangle_residues,rectangle_residues]
  have hx : ((reverse35 i).val%5=(7*a.1.val)%5) ↔ i.val%5=(7*b.1.val)%5 := by
    change (34-i.val)%5=(7*a.1.val)%5 ↔ i.val%5=(7*((7-a.1.val)%5))%5
    omega
  have hy : ((reverse35 i).val%7=(5*a.2.val)%7) ↔ i.val%7=(5*b.2.val)%7 := by
    change (34-i.val)%7=(5*a.2.val)%7 ↔ i.val%7=(5*((11-a.2.val)%7))%7
    omega
  simp only [hx,hy]

theorem inverse_coeff (c : Fin m → ℤ) (g t : ℕ) (hn : modulus m=g*35)
    (ht : 0<t) (htg : t<g) (i : Fin 35) :
    EvenCosetTransport.coeff m c g 35 (g-t) hn (by omega) i =
      -EvenCosetTransport.coeff m c g 35 t hn htg (reverse35 i) := by
  let j := embed (modulus m) g 35 t hn htg (reverse35 i)
  let k := embed (modulus m) g 35 (g-t) hn (by omega) i
  have hj : j.val=t+g*(34-i.val) := rfl
  have hk : k.val=g-t+g*i.val := rfl
  have hi := i.isLt
  have hsum : j.val+k.val=modulus m := by
    rw [hj,hk,hn]
    have H : 34-i.val+i.val=34 := by omega
    have hmul : g*(34-i.val)+g*i.val=g*34 := by rw [← Nat.mul_add,H]
    omega
  have hmir : mirror m j=k := by
    apply Fin.ext
    change (modulus m-j.val)%modulus m=k.val
    rw [show modulus m-j.val=k.val by omega,Nat.mod_eq_of_lt k.isLt]
  have hL := lift_mirror m c j
  rw [hmir] at hL
  change (-1:ℤ)^i.val*lift m c k= -((-1:ℤ)^(reverse35 i).val*lift m c j)
  rw [hL]
  have hpar : i.val%2=(reverse35 i).val%2 := by change i.val%2=(34-i.val)%2; omega
  have H (k : ℕ) : (-1:ℤ)^k=(-1:ℤ)^(k%2) := by
    conv_lhs => rw [← Nat.mod_add_div k 2,pow_add,pow_mul]
    norm_num
  rw [H i.val,H (reverse35 i).val,hpar]
  ring

theorem canonical_label (c : Fin m → ℤ) (g t : ℕ) (hn : modulus m=g*35)
    (ht : 0<t) (htg : t<g) (hne : 2*t≠g)
    (hpair : pairSupported c g t)
    (hrect : ∃ a : Fin 5 × Fin 7,
      EvenCosetTransport.coeff m c g 35 t hn htg=rectangle a ∨
      EvenCosetTransport.coeff m c g 35 t hn htg= -rectangle a) :
    ∃ k : pairCode g, 0<k.1.val ∧ 2*k.1.val<g ∧
      (k.1.val=t ∨ k.1.val=g-t) ∧ Encodes g hn c k := by
  obtain ⟨a,ha⟩ := hrect
  by_cases h : 2*t<g
  · rcases ha with ha|ha
    · exact ⟨(⟨t,htg⟩,a,true),ht,h,Or.inl rfl,hpair,by simpa [EvenSignedLabelCount.signed] using ha⟩
    · exact ⟨(⟨t,htg⟩,a,false),ht,h,Or.inl rfl,hpair,by simpa [EvenSignedLabelCount.signed] using ha⟩
  · have ht' : g-t<g := by omega
    have hpos : 0<g-t := by omega
    have hshort : 2*(g-t)<g := by omega
    obtain ⟨b,hb⟩ := reflected_rectangle a
    have hs : pairSupported c g (g-t) := by
      intro i hi
      rcases hpair i hi with H|H
      · right; omega
      · exact Or.inl H
    have H (i : Fin 35) := inverse_coeff c g t hn ht htg i
    rcases ha with ha|ha
    · refine ⟨(⟨g-t,ht'⟩,b,false),hpos,hshort,Or.inr rfl,hs,?_⟩
      funext i
      have he := H i
      rw [ha] at he
      simpa [EvenSignedLabelCount.signed,Pi.neg_apply,hb i] using he
    · refine ⟨(⟨g-t,ht'⟩,b,true),hpos,hshort,Or.inr rfl,hs,?_⟩
      funext i
      have he := H i
      rw [ha] at he
      simpa [EvenSignedLabelCount.signed,Pi.neg_apply,hb i] using he

theorem sector_full_half (U : Finset (Fin m)) (g t b : ℕ)
    (hn : modulus m=g*35) (ht : t<g) (hp : t%2=b)
    (hU : ∀ i : Fin m, (i.val+1)%2=b → i∈U) :
    half (residue (modulus m) g t)⊆U := by
  have hg : g%2=0 := by unfold modulus at hn; omega
  intro i hi
  apply hU
  have hdiv : 2∣g := Nat.dvd_of_mod_eq_zero hg
  rcases (mem_half _ i).mp hi with H|H
  · have he := Nat.mod_mod_of_dvd (idx m (i,false)).val hdiv
    rw [(Finset.mem_filter.mp H).2,hp] at he
    simpa [idx] using he.symm
  · have he := Nat.mod_mod_of_dvd (idx m (i,true)).val hdiv
    rw [(Finset.mem_filter.mp H).2,hp] at he
    change b=(modulus m-(i.val+1))%2 at he
    have hil := i.isLt
    unfold modulus at he
    omega

theorem actual_label_coverage (U : Finset (Fin m)) (c : Fin m → ℤ) (g t b : ℕ)
    (hn : modulus m=g*35) (ht : 0<t) (htg : t<g) (hne : 2*t≠g)
    (hp : t%2=b) (hU : ∀ i : Fin m,(i.val+1)%2=b → i∈U)
    (hpair : pairSupported c g t)
    (hrect : ∃ a : Fin 5 × Fin 7,
      EvenCosetTransport.coeff m c g 35 t hn htg=rectangle a ∨
      EvenCosetTransport.coeff m c g 35 t hn htg= -rectangle a) :
    ∃ k : pairCode g, k.1∈labels U g ∧ Encodes g hn c k := by
  classical
  obtain ⟨k,hk0,hk2,hk,henc⟩ := canonical_label c g t hn ht htg hne hpair hrect
  have hg : g%2=0 := by unfold modulus at hn; omega
  have hkpar : k.1.val%2=b := by rcases hk with h|h <;> rw [h] <;> omega
  exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk0,hk2,
    sector_full_half U g k.1.val b hn k.1.isLt hkpar hU⟩,henc⟩

end PathUAM.EvenNoncentral35
#print axioms PathUAM.EvenNoncentral35.rectangle_residues
#print axioms PathUAM.EvenNoncentral35.reflected_rectangle
#print axioms PathUAM.EvenNoncentral35.inverse_coeff
#print axioms PathUAM.EvenNoncentral35.canonical_label
#print axioms PathUAM.EvenNoncentral35.sector_full_half
#print axioms PathUAM.EvenNoncentral35.actual_label_coverage
