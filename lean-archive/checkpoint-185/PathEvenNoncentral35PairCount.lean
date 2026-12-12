import PathUAM.PathEvenNoncentral35Actual
import PathUAM.PathEvenPrimeSectorCount

/-! DP III §4.4. Count noncentral 35 relations by a canonical residue
and signed rectangle. A full coset need not lie in the nonzero support:
only its paired physical index set is used for packing. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenNoncentral35
open EvenParity EvenProjective CosetArrayTransport EvenPrimePairMass EvenPrimePartition
variable {m : ℕ}

theorem pair_coeff_ext (c d : Fin m → ℤ) (g t : ℕ)
    (hn : modulus m=g*35) (ht : 0<t) (htg : t<g)
    (hc : pairSupported c g t) (hd : pairSupported d g t)
    (he : EvenCosetTransport.coeff m c g 35 t hn htg =
      EvenCosetTransport.coeff m d g 35 t hn htg) : c=d := by
  have hsame (j : Fin (modulus m)) (hj : j.val%g=t) : lift m c j=lift m d j := by
    obtain ⟨l,hl⟩ := embed_surjective_on _ _ _ _ hn htg j hj
    have H := congrFun he l
    simp only [EvenCosetTransport.coeff,hl] at H
    exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1:ℤ)≠0)) H
  funext i
  let j := idx m (i,false)
  have hval (v : Fin m → ℤ) : lift m v j=v i := by simp [j,lift_idx]
  by_cases hj : j.val%g=t
  · simpa only [hval] using hsame j hj
  · by_cases hk : j.val%g=g-t
    · have hlt : j.val<modulus m := j.isLt
      have h0 : j.val≠0 := (idx_nonfixed m (i,false)).1
      have hmirror : j.val+(mirror m j).val=modulus m := by
        change j.val+(modulus m-j.val)%modulus m=modulus m
        rw [Nat.mod_eq_of_lt (by omega : modulus m-j.val<modulus m)]
        omega
      have H := inverse_residue g 35 (g-t) j.val (mirror m j).val
        (hmirror.trans hn) (by omega) (by omega) hk
      have H' := hsame (mirror m j) (by omega)
      rw [lift_mirror,lift_mirror,hval,hval] at H'
      omega
    · have hz (v : Fin m → ℤ) (hv : pairSupported v g t) : v i=0 := by
        by_contra h
        have hs : j∈support m v := (mem_support m v j).mpr (by simpa only [hval] using h)
        exact (hv j hs).elim hj hk
      rw [hz c hc,hz d hd]

def labels (U : Finset (Fin m)) (g : ℕ) : Finset (Fin g) := by
  classical
  exact Finset.univ.filter (fun t => 0<t.val ∧ 2*t.val<g ∧
    half (residue (modulus m) g t.val)⊆U)

def pairCode (g : ℕ) := Fin g × (Fin 5 × Fin 7) × Bool

def Encodes (g : ℕ) (hn : modulus m=g*35) (c : Fin m → ℤ)
    (k : pairCode g) : Prop :=
  pairSupported c g k.1.val ∧
  EvenCosetTransport.coeff m c g 35 k.1.val hn k.1.isLt =
    EvenSignedLabelCount.signed rectangle k.2.1 k.2.2

theorem code_unique (g : ℕ) (hn : modulus m=g*35) (c d : Fin m → ℤ)
    (k : pairCode g) (hk : 0<k.1.val)
    (hc : Encodes g hn c k) (hd : Encodes g hn d k) : c=d :=
  pair_coeff_ext c d g k.1.val hn hk k.1.isLt hc.1 hd.1 (hc.2.trans hd.2.symm)

theorem label_count (U : Finset (Fin m)) (g : ℕ) (hn : modulus m=g*35)
    (R : Finset (Fin m → ℤ))
    (hR : ∀ c∈R, ∃ k : pairCode g, k.1∈labels U g ∧ Encodes g hn c k) :
    R.card≤70*(labels U g).card := by
  classical
  let K := (labels U g).product (Finset.univ : Finset ((Fin 5 × Fin 7) × Bool))
  let f : ↥R → ↥K := fun c =>
    ⟨Classical.choose (hR c.val c.property),
      Finset.mem_product.mpr ⟨(Classical.choose_spec (hR c.val c.property)).1,Finset.mem_univ _⟩⟩
  have hf (c : ↥R) : Encodes g hn c.val (f c).val :=
    (Classical.choose_spec (hR c.val c.property)).2
  have hinj : Function.Injective f := by
    intro c d he
    apply Subtype.ext
    have hd := hf d
    rw [← he] at hd
    have hk : 0<(f c).val.1.val :=
      ((Finset.mem_filter.mp (Finset.mem_product.mp (f c).property).1).2).1
    exact code_unique g hn c.val d.val (f c).val hk (hf c) hd
  have H := Fintype.card_le_of_injective f hinj
  have he : K.card=(labels U g).card*70 := by
    simp [K,Finset.card_product,Fintype.card_prod]
  simpa [he,Nat.mul_comm 70] using H

theorem count_from_packing (U : Finset (Fin m)) (g : ℕ) (hn : modulus m=g*35)
    (R : Finset (Fin m → ℤ))
    (hR : ∀ c∈R, ∃ k : pairCode g, k.1∈labels U g ∧ Encodes g hn c k)
    (hpack : (labels U g).card*35≤U.card) :
    R.card≤2*U.card := by
  have H := label_count U g hn R hR
  omega

end PathUAM.EvenNoncentral35
#print axioms PathUAM.EvenNoncentral35.pair_coeff_ext
#print axioms PathUAM.EvenNoncentral35.code_unique
#print axioms PathUAM.EvenNoncentral35.label_count
#print axioms PathUAM.EvenNoncentral35.count_from_packing
