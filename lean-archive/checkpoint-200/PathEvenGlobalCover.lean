import PathUAM.PathEvenNoncentral35Coverage
import PathUAM.PathEvenPureSignatureCount
import PathUAM.PathEvenActualLargeCount
import PathUAM.PathEvenActual385
import PathUAM.PathEvenLargeUnits

/-! DP III §4: global cover of actual nonzero short relations.
The reduced witness is arbitrary, as required by NoMixed; selecting
a new witness would not suffice to negate NoMixed. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenGlobalCover
open EvenParity EvenProjective EvenBlockLocalization EvenMixedLocalization
open EvenLargeMixedCount Localization Conductor385Closure
open EvenPrimePairMass
variable {m : ℕ}

def Reduced (c : Fin m → ℤ) (d g t : ℕ)
    (C : Finset (Fin (modulus m))) : Prop :=
  C⊆support m c ∧ MinimalZero (term m c) C ∧
  1<d ∧ d%2=1 ∧ Squarefree d ∧ modulus m=g*d ∧ t<g ∧
  (∀ i∈C,i.val%g=t) ∧
  (∀ p : ℕ,p.Prime → p∣d → ∃ i∈C,∃ j∈C,i.val%(g*p)≠j.val%(g*p))

theorem reduced_mixed_shape (c : Fin m → ℤ) (h3 : ¬3∣modulus m)
    (hb : OddMoments.weight c≤10) (d g t : ℕ)
    (C : Finset (Fin (modulus m))) (h : Reduced c d g t C) (hnp : ¬d.Prime) :
    Shape d C.card := by
  classical
  obtain ⟨hC,hm,hd,hodd,hsq,hn,ht,hres,hred⟩ := h
  obtain ⟨S,hS,hcard,hs,hm'⟩ := selected_coset_transport c g d t hn ht C hC hm hres
  let B := EvenCosetTransport.coeff m c g d t hn ht
  let w := -(root m)^g
  have hw : IsPrimitiveRoot w d := EvenCosetTransport.reduced_root m g d hn hodd
  have hR (p : ℕ) (hp : p.Prime) (hpd : p∣d) :
      ∃ i∈S,∃ j∈S,i.val%p≠j.val%p :=
    selected_reduced g d t p hn ht C S hS (hred p hp hpd)
  have hf (p : ℕ) (hp : p.Prime) (hpd : p∣d) : 5≤p := by
    have hp2 := hp.two_le
    by_contra! he
    rcases (show p=2 ∨ p=3 ∨ p=4 by omega) with rfl|rfl|rfl
    · obtain ⟨k,hk⟩ := hpd
      omega
    · exact h3 (hpd.trans ⟨g,by rw [hn]; ring⟩)
    · norm_num at hp
  have hC20 : C.card≤20 := by
    have H := (Finset.card_le_card hC).trans (support_card_le m c)
    omega
  have hclass := ConductorInventory.normalized_inventory d hd hsq hw S B
    (fun i => i.val) (by omega) (fun i _ => i.isLt)
    (fun i _ j _ he => Fin.ext he) hm' hR hf
  have hmQ : MinimalZero (fun i : Fin d => ((B i:ℚ):ℂ)*w^i.val) S := by
    simpa only [Rat.cast_intCast] using hm'
  have hpair (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
      (hpd : p∣d) (hqd : q∣d) : p+q≤C.card+2 := by
    rw [← hcard]
    exact CyclicBudget.pair_of_divisors d hsq hw S (fun i => (B i:ℚ))
      (fun i => i.val) hmQ hR p q hp hq hne hpd hqd
  rcases hclass with hp|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (hnp hp).elim
  · have H := hpair 5 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    exact Or.inl (Or.inr (Or.inl ⟨rfl,by omega⟩))
  · have H := hpair 5 11 (by decide) (by decide) (by decide) (by decide) (by decide)
    exact Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl,by omega⟩)))
  · have H := hpair 5 13 (by decide) (by decide) (by decide) (by decide) (by decide)
    exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,by omega⟩))))
  · have H := hpair 5 17 (by decide) (by decide) (by decide) (by decide) (by decide)
    exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,by omega⟩)))))
  · have H := hpair 7 11 (by decide) (by decide) (by decide) (by decide) (by decide)
    exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,by omega⟩))))))
  · have H := hpair 7 13 (by decide) (by decide) (by decide) (by decide) (by decide)
    exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,by omega⟩))))))
  · have H := RelationTransport.indexed_triple_bound 5 7 11 (by decide) (by decide) (by decide)
      (by decide) (by decide) hw S B (fun i _ => i.isLt)
      (fun i _ j _ he => Fin.ext he) hm'
      (hR 5 (by decide) (by decide)) (hR 7 (by decide) (by decide))
      (hR 11 (by decide) (by decide))
    exact Or.inr ⟨rfl,by omega⟩

def Block35 (c : Fin m → ℤ) (g t : ℕ) : Prop :=
  ∃ C : Finset (Fin (modulus m)), Reduced c 35 g t C ∧ 10≤C.card

theorem nonpure_cover (c : Fin m → ℤ) (h3 : ¬3∣modulus m)
    (hb : OddMoments.weight c≤10) (hz : Phase.freq (energy m) c=0)
    (hp : ¬EvenPrimePartition.NoMixed m c) :
    (∃ g t,Block35 c g t) ∨ LargeBlock c 2 5 ∨ LargeBlock c 2 6 ∨
      LargeBlock c 2 8 ∨ LargeBlock c 3 5 ∨ LargeBlock c 3 6 := by
  classical
  unfold EvenPrimePartition.NoMixed at hp
  push_neg at hp
  obtain ⟨C,hC,hm,d,g,t,hd,hodd,hsq,hn,ht,hres,hred,hnp⟩ := hp
  have h : Reduced c d g t C := ⟨hC,hm,hd,hodd,hsq,hn,ht,hres,hred⟩
  have hsh := reduced_mixed_shape c h3 hb d g t C h hnp
  have large (r s : ℕ) (he : d=(2*r+1)*(2*s+1))
      (hr : (2*r+1).Prime) (hs : (2*s+1).Prime) (hbig : 14≤C.card) :
      LargeBlock c r s := by
    refine ⟨g,t,C,by simpa only [he] using hn,ht,hC,hm,
      by simpa only [he] using hsh,hbig,hres,?_,?_⟩
    · exact hred _ hr (by rw [he]; exact dvd_mul_right _ _)
    · exact hred _ hs (by rw [he]; exact dvd_mul_left _ _)
  rcases hsh with H|⟨he,hbig⟩
  · unfold BlockLocalization.Shape at H
    rcases H with ⟨hprime,_,_⟩|⟨he,hbig⟩|⟨he,hbig⟩|⟨he,hbig⟩|⟨he,hbig⟩|⟨he,hbig⟩|⟨he,hbig⟩
    · exact (hnp hprime).elim
    · left
      subst d
      exact ⟨g,t,C,h,hbig⟩
    · exact Or.inr (Or.inl (large 2 5 (by simpa using he) (by decide) (by decide) (by omega)))
    · exact Or.inr (Or.inr (Or.inl (large 2 6 (by simpa using he) (by decide) (by decide) (by omega))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (large 2 8 (by simpa using he) (by decide) (by decide) (by omega)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (large 3 5 (by simpa using he) (by decide) (by decide) (by omega))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (large 3 6 (by simpa using he) (by decide) (by decide) (by omega))))))
  · subst d
    exact (Even385Selected.actual_385_excluded c g t hn ht h3 hb hz C hC hm hbig hres hred).elim

theorem relation_cover (U : Finset (Fin m)) (c : Fin m → ℤ)
    (hU : ∀ i,c i≠0 → i∈U) (h3 : ¬3∣modulus m)
    (hb : OddMoments.weight c≤10) (hz : Phase.freq (energy m) c=0)
    (hnz : ∃ i,c i≠0) :
    Single U c 5 1 ∨ Single U c 5 2 ∨ Single U c 7 1 ∨ Double U c ∨
    (∃ g t,Block35 c g t) ∨ LargeBlock c 2 5 ∨ LargeBlock c 2 6 ∨
    LargeBlock c 2 8 ∨ LargeBlock c 3 5 ∨ LargeBlock c 3 6 := by
  classical
  by_cases hp : EvenPrimePartition.NoMixed m c
  · rcases single_or_double U c hU h3 hb hz hp hnz with h|h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (nonpure_cover c h3 hb hz hp))))

theorem noncentral_actual_labels (U : Finset (Fin m)) (c : Fin m → ℤ)
    (g t b : ℕ) (h : Block35 c g t) (ht0 : 0<t) (hne : 2*t≠g)
    (hb : OddMoments.weight c≤10)
    (hpar : ∀ i∈support m c,i.val%2=b)
    (hU : ∀ i : Fin m,(i.val+1)%2=b → i∈U) :
    ∃ (hn : modulus m=g*35),
      (∃ k : EvenNoncentral35.pairCode g,k.1∈EvenNoncentral35.labels U g ∧
        EvenNoncentral35.Encodes g hn c k) ∧
      OddMoments.weight c=10 ∧ ∀ i,(c i).natAbs≤1 := by
  obtain ⟨C,⟨hC,hm,hd,hodd,hsq,hn,ht,hres,hred⟩,hbig⟩ := h
  obtain ⟨hpair,hW,hunit,hrect⟩ := EvenNoncentral35.actual_noncentral_rectangle c g t hn ht0 ht hne hb C hC hm hbig hres
    (hred 5 (by decide) (by decide)) (hred 7 (by decide) (by decide))
  have hp : t%2=b := by
    obtain ⟨i,hi⟩ := hm.1
    have hg : g%2=0 := by unfold modulus at hn; omega
    have H := Nat.mod_mod_of_dvd i.val (Nat.dvd_of_mod_eq_zero hg : 2∣g)
    rw [hres i hi,hpar i (hC hi)] at H
    exact H
  exact ⟨hn,EvenNoncentral35.actual_label_coverage U c g t b hn ht0 ht hne hp hU hpair hrect,hW,hunit⟩

end PathUAM.EvenGlobalCover
#print axioms PathUAM.EvenGlobalCover.reduced_mixed_shape
#print axioms PathUAM.EvenGlobalCover.nonpure_cover
#print axioms PathUAM.EvenGlobalCover.relation_cover
#print axioms PathUAM.EvenGlobalCover.noncentral_actual_labels
