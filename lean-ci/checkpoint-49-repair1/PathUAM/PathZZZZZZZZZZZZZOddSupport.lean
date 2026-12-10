import PathUAM.PathZZZZZZZZZZZFastOccupancy
import PathUAM.PathZZZZZZZZZZZGeneralOddBudget

/-! Support restrictions for the independent Fourier polynomial in Part I.
The relation inventory only needs even weight at most ten and charge zero
or positive two, since the target sums have a fixed orientation. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.OddSupport
open OddMoments LargePrimeGap FreeMoments FastOccupancy GeneralOddBudget
abbrev Vec (m : ℕ) := Fin m → ℤ
variable {m : ℕ}

private theorem cost_map (l : List ℤ) : cost l = (l.map Int.natAbs).sum := by
  induction l with
  | nil => rfl
  | cons d l ih => simp [cost,ih]

theorem cost_ofFn (v : Vec m) : cost (List.ofFn v) = weight v := by
  rw [cost_map,List.map_ofFn,List.sum_ofFn] <;> rfl

theorem coeff_zero_of_weight (k : ℕ) (v : Vec m) (h : 2*k < weight v) :
    freeCoeff m k v = 0 := by
  rw [coeff_eq_ways]
  have hz : Q25.ways (List.ofFn v) k k = 0 := by
    apply ways_zero
    intro hv
    have hc := hv.1
    rw [cost_ofFn] at hc
    omega
  simp [hz]

theorem trial_zero_of_weight (v : Vec m) (h : 8 < weight v) :
    freeTrialCoeff m v = 0 := by
  unfold freeTrialCoeff
  rw [coeff_zero_of_weight 0 v (by omega),coeff_zero_of_weight 1 v (by omega),
      coeff_zero_of_weight 2 v (by omega),coeff_zero_of_weight 3 v (by omega),
      coeff_zero_of_weight 4 v (by omega)] <;> ring

theorem trial_zero_of_charge (v : Vec m) (h : charge v ≠ 0) :
    freeTrialCoeff m v = 0 := by
  simp [freeTrialCoeff,zero_charge_coeff _ _ h]

private theorem weight_sub_le (v w : Vec m) : weight (v-w) ≤ weight v + weight w := by
  have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ => Int.natAbs_sub_le (v i) (w i))
  rw [Finset.sum_add_distrib] at H
  exact H

theorem charge_sub (v w : Vec m) : charge (v-w) = charge v-charge w := by
  simp [charge,Pi.sub_apply,Finset.sum_sub_distrib]

theorem charge_code (x : Target m) : charge (code x) = 0 ∨ charge (code x) = 2 := by
  rcases x with ⟨⟨i,j⟩,h⟩ | ⟨⟨i,j⟩,h⟩
  · left; simp [charge,OddMoments.code,unit,Pi.sub_apply,Finset.sum_sub_distrib]
  · right; simp [charge,OddMoments.code,unit,Pi.add_apply,Finset.sum_add_distrib]

private def negMass (v : Vec m) : ℕ := ∑ i, if v i < 0 then (v i).natAbs else 0

theorem weight_charge (v : Vec m) : (weight v : ℤ) = charge v + 2*(negMass v : ℤ) := by
  unfold weight charge negMass
  simp only [Nat.cast_sum]
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  by_cases h : v i < 0
  · rw [if_pos h]
    have hh := Int.ofNat_natAbs_of_nonpos (show v i ≤ 0 by omega)
    omega
  · rw [if_neg h]
    have hh := Int.natAbs_of_nonneg (show 0 ≤ v i by omega)
    omega

theorem cost_zero_of_weight (c : Vec m) (h : 10 < weight c) : relationCost m c = 0 := by
  have h0 : weight (0-c) = weight c := by simp [weight,Pi.neg_apply]
  have hz := trial_zero_of_weight (0-c) (by omega)
  have ht (x : Target m) : freeTrialCoeff m (code x-c) = 0 := by
    have hsub := weight_sub_le (code x) (code x-c)
    rw [show code x-(code x-c)=c by abel] at hsub
    have hw := code_weight x
    exact trial_zero_of_weight _ (by omega)
  have hn : freeTrialCoeff m (-c) = 0 := by simpa only [zero_sub] using hz
  simp [relationCost,hn,ht]

theorem cost_zero_of_charge (c : Vec m) (h0 : charge c ≠ 0) (h2 : charge c ≠ 2) :
    relationCost m c = 0 := by
  have hz : freeTrialCoeff m (0-c) = 0 := by
    apply trial_zero_of_charge
    rw [charge_sub]
    have h : charge (0 : Vec m) = 0 := by simp [charge]
    omega
  have ht (x : Target m) : freeTrialCoeff m (code x-c) = 0 := by
    apply trial_zero_of_charge
    rw [charge_sub]
    rcases charge_code x with h|h <;> omega
  have hn : freeTrialCoeff m (-c) = 0 := by simpa only [zero_sub] using hz
  simp [relationCost,hn,ht]

def Relevant (c : Vec m) : Prop :=
  weight c ≤ 10 ∧ weight c % 2 = 0 ∧ (charge c = 0 ∨ charge c = 2)

instance (c : Vec m) : Decidable (Relevant c) := by unfold Relevant; infer_instance

theorem cost_zero_of_irrelevant (c : Vec m) (h : ¬ Relevant c) : relationCost m c = 0 := by
  by_cases hb : weight c ≤ 10
  · by_cases hc : charge c = 0 ∨ charge c = 2
    · have hp := weight_charge c
      have he : weight c % 2 = 0 := by rcases hc with h0|h2 <;> omega
      exact False.elim (h ⟨hb,he,hc⟩)
    · exact cost_zero_of_charge c (fun h0 => hc (Or.inl h0)) (fun h2 => hc (Or.inr h2))
  · exact cost_zero_of_weight c (by omega)

/-- Dropping all irrelevant relations is an equality of total absolute costs. -/
theorem total_cost_restrict (S : Finset (Vec m)) :
    (∑ c ∈ S, relationCost m c) = ∑ c ∈ S.filter Relevant, relationCost m c := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl; intro c _
  by_cases h : Relevant c
  · simp [h]
  · simp [h,cost_zero_of_irrelevant c h]

/-- The classification can ignore negative-charge relations entirely. -/
theorem uniform_of_relevant_cost (m : ℕ) (hm : 3 ≤ m) (h3 : ¬ 3 ∣ 2*m+1)
    (S : Finset (Vec m))
    (hS : ∀ v : Vec m, weight v ≤ 10 → (Phase.freq (energy m) v=0 ↔ v ∈ S))
    (hcost : (∑ c ∈ (S.erase 0).filter Relevant, relationCost m c) ≤ 696) :
    Walk.UniformAverageMixing (2*m) := by
  apply uniform_of_relation_cost m hm h3 S hS
  rwa [total_cost_restrict]

/-- A finite inventory exists for every radius. The box is only a proof of
finiteness; no enumeration of its exponentially many points is needed. -/
noncomputable def relationBall (m B : ℕ) : Finset (Vec m) := by
  classical
  exact (Finset.univ.image (fun f : Fin m → Fin (2*B+1) =>
    fun i => ((f i).val : ℤ)-(B:ℤ))).filter
      (fun v => weight v ≤ B ∧ Phase.freq (energy m) v = 0)

theorem mem_relationBall (B : ℕ) (v : Vec m) :
    v ∈ relationBall m B ↔ weight v ≤ B ∧ Phase.freq (energy m) v = 0 := by
  classical
  unfold relationBall
  rw [Finset.mem_filter]
  constructor
  · intro h; exact h.2
  · rintro ⟨hw,hz⟩
    have hb (i : Fin m) : (v i).natAbs ≤ B := by
      have h := Finset.single_le_sum (f := fun j : Fin m => (v j).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      exact h.trans hw
    have hr (i : Fin m) : -(B:ℤ) ≤ v i ∧ v i ≤ (B:ℤ) := by
      have h := hb i
      by_cases hs : 0 ≤ v i
      · have he := Int.natAbs_of_nonneg hs
        omega
      · have he := Int.ofNat_natAbs_of_nonpos (show v i ≤ 0 by omega)
        omega
    let f (i : Fin m) : Fin (2*B+1) := ⟨(v i+(B:ℤ)).toNat,by have h := hr i; omega⟩
    refine ⟨Finset.mem_image.mpr ⟨f,Finset.mem_univ _,?_⟩,hw,hz⟩
    funext i
    have h := hr i
    change ((v i+(B:ℤ)).toNat:ℤ)-(B:ℤ) = v i
    rw [Int.toNat_of_nonneg (by omega)]
    omega

theorem relationBall_spec (B : ℕ) (v : Vec m) (hv : weight v ≤ B) :
    Phase.freq (energy m) v = 0 ↔ v ∈ relationBall m B := by
  rw [mem_relationBall]
  simp [hv]

end PathUAM.OddSupport
#print axioms PathUAM.OddSupport.cost_ofFn
#print axioms PathUAM.OddSupport.coeff_zero_of_weight
#print axioms PathUAM.OddSupport.trial_zero_of_weight
#print axioms PathUAM.OddSupport.trial_zero_of_charge
#print axioms PathUAM.OddSupport.charge_sub
#print axioms PathUAM.OddSupport.charge_code
#print axioms PathUAM.OddSupport.weight_charge
#print axioms PathUAM.OddSupport.cost_zero_of_weight
#print axioms PathUAM.OddSupport.cost_zero_of_charge
#print axioms PathUAM.OddSupport.cost_zero_of_irrelevant
#print axioms PathUAM.OddSupport.total_cost_restrict
#print axioms PathUAM.OddSupport.uniform_of_relevant_cost

#print axioms PathUAM.OddSupport.mem_relationBall
#print axioms PathUAM.OddSupport.relationBall_spec
