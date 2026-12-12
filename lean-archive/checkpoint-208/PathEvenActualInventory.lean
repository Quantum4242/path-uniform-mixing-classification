import PathUAM.PathEvenConcreteClasses
import PathUAM.PathEvenPureRealCount

/-! DP III §5. Seven-pattern inventory for actual ambient parity relations.
No disjointness of the nineteen geometric families is required. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenGlobalCover
open EvenParity EvenProjective EvenCentral35 EvenLargeMixedCount EvenPrimePairMass
variable {m : ℕ}

def cap (p : Fin 7) : ℕ := ![1,1,1,1,1,2,2] p

theorem class_signature (U : Finset (Fin m)) (c : Fin m → ℤ) (j : Fin 19)
    (h : classPred U j c) (h3 : ¬3∣modulus m)
    (hb : OddMoments.weight c≤10) (hz : Phase.freq (energy m) c=0) :
    physicalSignature c=sig (classPattern j) ∧ ∀ i,(c i).natAbs≤cap (classPattern j) := by
  fin_cases j
  · have H := single_signature U c 5 1 h
    exact ⟨Prod.ext (by simpa using H.1) H.2,single_cap U c 5 1 h⟩
  · have H := single_signature U c 7 1 h
    exact ⟨Prod.ext (by simpa using H.1) H.2,single_cap U c 7 1 h⟩
  · have H := double_signature U c h
    exact ⟨Prod.ext H.1 H.2,units_of_signature c (H.1.trans H.2.symm)⟩
  · have H := single_signature U c 5 2 h
    exact ⟨Prod.ext (by simpa using H.1) H.2,single_cap U c 5 2 h⟩
  · have H : SymFamily c ∧ physicalSignature c=(5,5) := h
    refine ⟨H.2,?_⟩
    apply units_of_signature c
    have h1 := congrArg Prod.fst H.2
    have h2 := congrArg Prod.snd H.2
    exact h1.trans h2.symm
  · have H : SymFamily c ∧ physicalSignature c=(8,8) := h
    refine ⟨H.2,?_⟩
    apply units_of_signature c
    have h1 := congrArg Prod.fst H.2
    have h2 := congrArg Prod.snd H.2
    exact h1.trans h2.symm
  · have H : SymFamily c ∧ physicalSignature c=(9,9) := h
    refine ⟨H.2,?_⟩
    apply units_of_signature c
    have h1 := congrArg Prod.fst H.2
    have h2 := congrArg Prod.snd H.2
    exact h1.trans h2.symm
  · have H : SymFamily c ∧ physicalSignature c=(10,10) := h
    refine ⟨H.2,?_⟩
    apply units_of_signature c
    have h1 := congrArg Prod.fst H.2
    have h2 := congrArg Prod.snd H.2
    exact h1.trans h2.symm
  · have H : SymFamily c ∧ physicalSignature c=(10,5) := h
    refine ⟨H.2,?_⟩
    exact sym_family_cap c H.1
  · have H : SymFamily c ∧ physicalSignature c=(10,9) := h
    refine ⟨H.2,?_⟩
    exact sym_family_cap c H.1
  · exact ⟨anti_family_signature c h,anti_family_cap c h⟩
  · obtain ⟨hw,hu⟩ := noncentral_signature c h hb
    exact ⟨Prod.ext hw ((unit_signature c hu).symm.trans hw),hu⟩
  · exact companion_signature U c h
  · have H : LargeBlock c 2 5 ∧ OddMoments.weight c=7 := h
    have hu := actual_large_units c 2 5 (by decide) h3 hb hz H.1
    exact ⟨Prod.ext H.2 ((unit_signature c hu).symm.trans H.2),hu⟩
  · have H : LargeBlock c 2 5 ∧ OddMoments.weight c=10 := h
    have hu := actual_large_units c 2 5 (by decide) h3 hb hz H.1
    exact ⟨Prod.ext H.2 ((unit_signature c hu).symm.trans H.2),hu⟩
  · have H : LargeBlock c 2 6 ∧ OddMoments.weight c=8 := h
    have hu := actual_large_units c 2 6 (by decide) h3 hb hz H.1
    exact ⟨Prod.ext H.2 ((unit_signature c hu).symm.trans H.2),hu⟩
  · have H : LargeBlock c 2 8 ∧ OddMoments.weight c=10 := h
    have hu := actual_large_units c 2 8 (by decide) h3 hb hz H.1
    exact ⟨Prod.ext H.2 ((unit_signature c hu).symm.trans H.2),hu⟩
  · have H : LargeBlock c 3 5 ∧ OddMoments.weight c=8 := h
    have hu := actual_large_units c 3 5 (by decide) h3 hb hz H.1
    exact ⟨Prod.ext H.2 ((unit_signature c hu).symm.trans H.2),hu⟩
  · have H : LargeBlock c 3 6 ∧ OddMoments.weight c=9 := h
    have hu := actual_large_units c 3 6 (by decide) h3 hb hz H.1
    exact ⟨Prod.ext H.2 ((unit_signature c hu).symm.trans H.2),hu⟩

theorem grouped_card (U : Finset (Fin m)) (b : ℕ)
    (hU : ∀ i : Fin m,(i.val+1)%2=b → i∈U)
    (R : Finset (Fin m → ℤ)) (h3 : ¬3∣modulus m)
    (hR : ∀ c∈R,OddMoments.weight c≤10 ∧ Phase.freq (energy m) c=0 ∧
      ∀ i∈support m c,i.val%2=b)
    (J : (Fin m → ℤ) → Fin 19)
    (hJ : ∀ c∈R,classPred U (J c) c) (p : Fin 7) :
    (R.filter (fun c => classPattern (J c)=p)).card≤
      ∑ j∈(Finset.univ.filter (fun j : Fin 19 => classPattern j=p)),classBound U.card j := by
  classical
  let I := Finset.univ.filter (fun j : Fin 19 => classPattern j=p)
  let S := fun j : Fin 19 => R.filter (fun c => J c=j)
  apply cover_card _ I S (classBound U.card)
  · intro c hc
    obtain ⟨hc,hp⟩ := Finset.mem_filter.mp hc
    exact ⟨J c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,Finset.mem_filter.mpr ⟨hc,rfl⟩⟩
  · intro j _
    apply actual_class_count U b hU _ j h3
    intro c hc
    obtain ⟨hc,he⟩ := Finset.mem_filter.mp hc
    exact ⟨he ▸ hJ c hc,hR c hc⟩

theorem grouped_bound_real (n : ℕ) (hn : 35≤n) (p : Fin 7) :
    ((∑ j∈(Finset.univ.filter (fun j : Fin 19 => classPattern j=p)),classBound n j : ℕ):ℝ)
      ≤ EvenEnvelope.multiplicity (n:ℝ) p := by
  have h5 := single_real_bound (2*(n/5)) n 5 (by decide) le_rfl
  have h7 := single_real_bound (2*(n/7)) n 7 (by decide) le_rfl
  have h10 := double_real_bound (4*(n/5).choose 2) n (by omega) le_rfl
  have hcomp : (4*(n/5):ℕ)≤2*(2*(n/5)) := by omega
  have hcomp' : ((4*(n/5):ℕ):ℝ)≤4*(n:ℝ)/5 := by
    have h : ((4*(n/5):ℕ):ℝ)≤2*((2*(n/5):ℕ):ℝ) := by exact_mod_cast hcomp
    linarith
  fin_cases p <;>
    simp only [Finset.sum_filter,Fin.sum_univ_succ,Fin.sum_univ_zero] <;>
    norm_num [classPattern,classBound,EvenEnvelope.multiplicity,Matrix.cons_val_zero,Matrix.cons_val_succ] at * <;>
    push_cast at * <;> linarith

theorem actual_inventory (U : Finset (Fin m)) (b : ℕ)
    (hsector : ∀ i : Fin m,(i.val+1)%2=b → i∈U)
    (R : Finset (Fin m → ℤ)) (h3 : ¬3∣modulus m) (hn : 35≤U.card)
    (hR : ∀ c∈R,(∀ i,c i≠0 → i∈U) ∧ OddMoments.weight c≤10 ∧
      Phase.freq (energy m) c=0 ∧ (∀ i∈support m c,i.val%2=b) ∧ ∃ i,c i≠0) :
    ∃ classify : (Fin m → ℤ) → Fin 7,
      (∀ c∈R,physicalSignature c=sig (classify c) ∧ ∀ i,(c i).natAbs≤cap (classify c)) ∧
      ∀ p : Fin 7,((R.filter (fun c => classify c=p)).card:ℝ)≤
        EvenEnvelope.multiplicity (U.card:ℝ) p := by
  classical
  have H (c : Fin m → ℤ) (hc : c∈R) : ∃ j,classPred U j c := by
    obtain ⟨hu,hb,hz,hpar,hnz⟩ := hR c hc
    exact actual_class_cover U c hu h3 hb hz hnz
  let J (c : Fin m → ℤ) : Fin 19 := if hc : c∈R then Classical.choose (H c hc) else 0
  have hJ (c : Fin m → ℤ) (hc : c∈R) : classPred U (J c) c := by
    simpa only [J,dif_pos hc] using Classical.choose_spec (H c hc)
  refine ⟨fun c => classPattern (J c),?_,?_⟩
  · intro c hc
    exact class_signature U c (J c) (hJ c hc) h3 (hR c hc).2.1 (hR c hc).2.2.1
  · intro p
    have h := grouped_card U b hsector R h3
      (fun c hc => ⟨(hR c hc).2.1,(hR c hc).2.2.1,(hR c hc).2.2.2.1⟩) J hJ p
    have h' : ((R.filter (fun c => classPattern (J c)=p)).card:ℝ)≤
        ((∑ j∈(Finset.univ.filter (fun j : Fin 19 => classPattern j=p)),classBound U.card j : ℕ):ℝ) := by
      exact_mod_cast h
    exact h'.trans (grouped_bound_real U.card hn p)

end PathUAM.EvenGlobalCover
#print axioms PathUAM.EvenGlobalCover.class_signature
#print axioms PathUAM.EvenGlobalCover.grouped_card
#print axioms PathUAM.EvenGlobalCover.grouped_bound_real
#print axioms PathUAM.EvenGlobalCover.actual_inventory
