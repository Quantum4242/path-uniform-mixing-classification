import PathUAM.PathEvenPhysicalPatterns
import PathUAM.PathEvenEnvelope

/-! DP III §5: concrete actual signatures and the seven-class
multiplicity budget, in the ambient physical sector. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenGlobalCover
open EvenParity EvenProjective EvenCentral35 EvenLargeMixedCount EvenPrimePairMass
variable {m : ℕ}

theorem unit_signature (c : Fin m → ℤ) (h : ∀ i,(c i).natAbs≤1) :
    OddMoments.weight c=EvenPrimePairMass.occupied c := by
  unfold OddMoments.weight EvenPrimePairMass.occupied
  apply Finset.sum_congr rfl
  intro i _
  have hi := h i
  split <;> omega

theorem single_cap (U : Finset (Fin m)) (c : Fin m → ℤ) (p A : ℕ)
    (h : Single U c p A) : ∀ i,(c i).natAbs≤A := by
  obtain ⟨S,hS,hC,hzero⟩ := h
  obtain ⟨_,_,_,_,hcoef⟩ := component_stat c S p A hC
  intro i
  by_cases hi : i∈S
  · exact (hcoef i hi).le
  · simp [hzero i hi]

theorem companion_signature (U : Finset (Fin m)) (c : Fin m → ℤ)
    (h : CompanionFamily U c) :
    physicalSignature c=(10,10) ∧ ∀ i,(c i).natAbs≤1 := by
  obtain ⟨g,hn,hg,a,b,ha,hs,hb,he,hsep⟩ := h
  have ha' : OddMoments.weight a=EvenPrimePairMass.occupied a := by
    have h1 := congrArg Prod.fst hs
    have h2 := congrArg Prod.snd hs
    change OddMoments.weight a=5 at h1
    change EvenPrimePairMass.occupied a=5 at h2
    omega
  have hb' := single_signature U b 5 1 hb
  have hu := units_of_signature a ha'
  have hv := single_cap U b 5 1 hb
  have hc : ∀ i,(c i).natAbs≤1 := by
    intro i
    rw [he,Pi.add_apply]
    rcases hsep i with h|h
    · simpa [h] using hv i
    · simpa [h] using hu i
  have hw : OddMoments.weight c=OddMoments.weight a+OddMoments.weight b := by
    unfold OddMoments.weight
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [he,Pi.add_apply]
    rcases hsep i with h|h <;> simp [h]
  have h1 := congrArg Prod.fst hs
  change OddMoments.weight a=5 at h1
  have hw10 : OddMoments.weight c=10 := by omega
  exact ⟨Prod.ext hw10 (by
    change EvenPrimePairMass.occupied c=10
    rw [← unit_signature c hc,hw10]),hc⟩

def sig (p : Fin 7) : ℕ × ℕ := ![(5,5),(7,7),(8,8),(9,9),(10,10),(10,5),(10,9)] p

def classPred (U : Finset (Fin m)) (j : Fin 19) (c : Fin m → ℤ) : Prop :=
  ![Single U c 5 1,Single U c 7 1,Double U c,Single U c 5 2,
    SymFamily c ∧ physicalSignature c=(5,5),
    SymFamily c ∧ physicalSignature c=(8,8),
    SymFamily c ∧ physicalSignature c=(9,9),
    SymFamily c ∧ physicalSignature c=(10,10),
    SymFamily c ∧ physicalSignature c=(10,5),
    SymFamily c ∧ physicalSignature c=(10,9),
    AntiFamily c,Noncentral35 c,CompanionFamily U c,
    LargeBlock c 2 5 ∧ OddMoments.weight c=7,
    LargeBlock c 2 5 ∧ OddMoments.weight c=10,
    LargeBlock c 2 6 ∧ OddMoments.weight c=8,
    LargeBlock c 2 8 ∧ OddMoments.weight c=10,
    LargeBlock c 3 5 ∧ OddMoments.weight c=8,
    LargeBlock c 3 6 ∧ OddMoments.weight c=9] j

def classPattern (j : Fin 19) : Fin 7 := ![0,1,4,5,0,2,3,4,5,6,6,4,4,1,4,2,4,2,3] j

def classBound (n : ℕ) (j : Fin 19) : ℕ :=
  ![2*(n/5),2*(n/7),4*(n/5).choose 2,2*(n/5),2,18,12,4,2,6,24,
    2*n,4*(n/5),2,10,2,2,2,2] j

theorem actual_class_cover (U : Finset (Fin m)) (c : Fin m → ℤ)
    (hU : ∀ i,c i≠0 → i∈U) (h3 : ¬3∣modulus m)
    (hb : OddMoments.weight c≤10) (hz : Phase.freq (energy m) c=0)
    (hnz : ∃ i,c i≠0) :
    ∃ j : Fin 19,classPred U j c := by
  have large (r s : ℕ) (hshape : (r=2 ∧ s=5) ∨ (r=2 ∧ s=6) ∨ (r=2 ∧ s=8) ∨
      (r=3 ∧ s=5) ∨ (r=3 ∧ s=6)) (h : LargeBlock c r s) :
      ∃ j : Fin 19,classPred U j c := by
    rcases large_weight_cases c r s hshape h3 hb hz h with H|H|H|H|H|H
    · obtain ⟨rfl,rfl,hw⟩ := H
      exact ⟨13,h,hw⟩
    · obtain ⟨rfl,rfl,hw⟩ := H
      exact ⟨14,h,hw⟩
    · obtain ⟨rfl,rfl,hw⟩ := H
      exact ⟨15,h,hw⟩
    · obtain ⟨rfl,rfl,hw⟩ := H
      exact ⟨16,h,hw⟩
    · obtain ⟨rfl,rfl,hw⟩ := H
      exact ⟨17,h,hw⟩
    · obtain ⟨rfl,rfl,hw⟩ := H
      exact ⟨18,h,hw⟩
  rcases relation_cover U c hU h3 hb hz hnz with h|h|h|h|h|h|h|h|h|h
  · exact ⟨0,h⟩
  · exact ⟨3,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
  · obtain ⟨g,t,h⟩ := h
    rcases block35_family_cover U c g t h h3 hb hz hU with h|h|h|h
    · exact ⟨11,h⟩
    · rcases sym_family_signature c h with H|H|H|H|H|H
      · exact ⟨4,h,H⟩
      · exact ⟨8,h,H⟩
      · exact ⟨5,h,H⟩
      · exact ⟨6,h,H⟩
      · exact ⟨7,h,H⟩
      · exact ⟨9,h,H⟩
    · exact ⟨10,h⟩
    · exact ⟨12,h⟩
  · exact large 2 5 (by decide) h
  · exact large 2 6 (by decide) h
  · exact large 2 8 (by decide) h
  · exact large 3 5 (by decide) h
  · exact large 3 6 (by decide) h

theorem actual_class_count (U : Finset (Fin m)) (b : ℕ)
    (hU : ∀ i : Fin m,(i.val+1)%2=b → i∈U)
    (R : Finset (Fin m → ℤ)) (j : Fin 19)
    (h3 : ¬3∣modulus m)
    (hR : ∀ c∈R,classPred U j c ∧ OddMoments.weight c≤10 ∧
      Phase.freq (energy m) c=0 ∧ ∀ i∈support m c,i.val%2=b) :
    R.card≤classBound U.card j := by
  fin_cases j
  · exact single_count_unconditional U 5 1 (by decide) (by decide) R (fun c hc => (hR c hc).1)
  · exact single_count_unconditional U 7 1 (by decide) (by decide) R (fun c hc => (hR c hc).1)
  · exact double_count_unconditional U R (fun c hc => (hR c hc).1)
  · exact single_count_unconditional U 5 2 (by decide) (by decide) R (fun c hc => (hR c hc).1)
  · have H := sym_family_count R 5 5 (fun c hc => (hR c hc).1)
    rw [show (symClass 5 5).card=2 by decide +kernel] at H
    exact H
  · have H := sym_family_count R 8 8 (fun c hc => (hR c hc).1)
    rw [show (symClass 8 8).card=18 by decide +kernel] at H
    exact H
  · have H := sym_family_count R 9 9 (fun c hc => (hR c hc).1)
    rw [show (symClass 9 9).card=12 by decide +kernel] at H
    exact H
  · have H := sym_family_count R 10 10 (fun c hc => (hR c hc).1)
    rw [show (symClass 10 10).card=4 by decide +kernel] at H
    exact H
  · have H := sym_family_count R 10 5 (fun c hc => (hR c hc).1)
    rw [show (symClass 10 5).card=2 by decide +kernel] at H
    exact H
  · have H := sym_family_count R 10 9 (fun c hc => (hR c hc).1)
    rw [show (symClass 10 9).card=6 by decide +kernel] at H
    exact H
  · exact anti_family_count R (fun c hc => (hR c hc).1)
  · exact noncentral_count_unconditional U b hU R (fun c hc => ⟨(hR c hc).1,(hR c hc).2.1,(hR c hc).2.2.2⟩)
  · exact companion_family_count U R (fun c hc => (hR c hc).1)
  · exact count_2_5_7 R h3 (fun c hc => ⟨(hR c hc).2.1,(hR c hc).2.2.1,(hR c hc).1.1,(hR c hc).1.2⟩)
  · exact count_2_5_10 R h3 (fun c hc => ⟨(hR c hc).2.1,(hR c hc).2.2.1,(hR c hc).1.1,(hR c hc).1.2⟩)
  · exact count_2_6_8 R h3 (fun c hc => ⟨(hR c hc).2.1,(hR c hc).2.2.1,(hR c hc).1.1,(hR c hc).1.2⟩)
  · exact count_2_8_10 R h3 (fun c hc => ⟨(hR c hc).2.1,(hR c hc).2.2.1,(hR c hc).1.1,(hR c hc).1.2⟩)
  · exact count_3_5_8 R h3 (fun c hc => ⟨(hR c hc).2.1,(hR c hc).2.2.1,(hR c hc).1.1,(hR c hc).1.2⟩)
  · exact count_3_6_9 R h3 (fun c hc => ⟨(hR c hc).2.1,(hR c hc).2.2.1,(hR c hc).1.1,(hR c hc).1.2⟩)

end PathUAM.EvenGlobalCover
#print axioms PathUAM.EvenGlobalCover.unit_signature
#print axioms PathUAM.EvenGlobalCover.single_cap
#print axioms PathUAM.EvenGlobalCover.companion_signature
#print axioms PathUAM.EvenGlobalCover.actual_class_cover
#print axioms PathUAM.EvenGlobalCover.actual_class_count
