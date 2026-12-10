import PathUAM.PathZZZZZZZZZZZZZZZZTargetCounts
import PathUAM.PathZZZZZZZZZZZZZZOddCostBounds

/-! DP I §4: from the four signed coefficient patterns and the six
inventory cardinalities to the manuscript's exact total bounds. No claim
of an exhaustive cyclotomic classification is made in this module. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.ClassCosts
open OddMoments FreeMoments GeneralOddBudget TargetCancellation TargetCounts OddCostBounds
variable {m : ℕ}

/-- Type I: five positive and five negative unit entries, with charge zero. -/
def ShapeI (c : Fin m → ℤ) : Prop :=
  weight c = 10 ∧ charge c = 0 ∧ (positive c).card = 5 ∧ (negative c).card = 5

/-- Types II/V: five positive unit entries, three negative unit entries. -/
def ShapeII (c : Fin m → ℤ) : Prop :=
  weight c = 8 ∧ charge c = 2 ∧ (positive c).card = 5 ∧ (doubled c).card = 0

/-- Types III/IV: six positive unit entries, four negative unit entries. -/
def ShapeIII (c : Fin m → ℤ) : Prop :=
  weight c = 10 ∧ charge c = 2 ∧ (positive c).card = 6 ∧ (doubled c).card = 0

/-- Type VI: three positive entries of magnitude two. -/
def ShapeVI (c : Fin m → ℤ) : Prop :=
  weight c = 10 ∧ charge c = 2 ∧ (positive c).card = 3 ∧ (doubled c).card = 3

theorem cost_nonneg (c : Fin m → ℤ) : 0 ≤ relationCost m c := by
  unfold relationCost
  positivity

theorem typeI_cost (hm : 0 < m) (c : Fin m → ℤ) (h : ShapeI c) :
    relationCost m c ≤ 1411200/(m:ℝ)^4 := by
  rcases h with ⟨hw,hq,hp,hn⟩
  have H := cost_ten c hm hw
  have hN := difference_count c hq
  rw [hp,hn] at hN
  have hR : ((matched c 2).card:ℝ) ≤ 25 := by exact_mod_cast hN
  have hb : 0 ≤ 28224/(m:ℝ)^4 := by positivity
  calc
    _ ≤ 2*((matched c 2).card:ℝ)*(28224/(m:ℝ)^4) := H
    _ ≤ 2*25*(28224/(m:ℝ)^4) := mul_le_mul_of_nonneg_right (by linarith) hb
    _ = _ := by ring

theorem typeII_cost (hm : 0 < m) (c : Fin m → ℤ) (h : ShapeII c) :
    relationCost m c ≤ 1451520/(m:ℝ)^3 := by
  rcases h with ⟨hw,hq,hp,hd⟩
  have H := cost_eight c hm hw hq
  have h2 := two_hit_count c hq
  have h1 := one_hit_count c hq
  rw [hp,hd] at h2
  rw [hp] at h1
  have h2N : (matched c 2).card ≤ 10 := by
    rw [show (5:ℕ).choose 2 + 0 = 10 by decide] at h2
    exact h2
  have h2R : ((matched c 2).card:ℝ) ≤ 10 := by exact_mod_cast h2N
  have h1R : ((matched c 1).card:ℝ) ≤ 5*(m:ℝ) := by exact_mod_cast h1
  have hb2 : 0 ≤ 58464/(m:ℝ)^3 := by positivity
  have hb1 : 0 ≤ 28224/(m:ℝ)^4 := by positivity
  have H2 := mul_le_mul_of_nonneg_right h2R hb2
  have H1 := mul_le_mul_of_nonneg_right h1R hb1
  have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  calc
    _ ≤ 2*(10*(58464/(m:ℝ)^3) + (5*(m:ℝ))*(28224/(m:ℝ)^4)) := by linarith
    _ = _ := by field_simp [hm0] <;> ring

theorem typeIII_cost (hm : 0 < m) (c : Fin m → ℤ) (h : ShapeIII c) :
    relationCost m c ≤ 846720/(m:ℝ)^4 := by
  rcases h with ⟨hw,hq,hp,hd⟩
  have H := cost_ten c hm hw
  have hN := two_hit_count c hq
  rw [hp,hd] at hN
  have hN' : (matched c 2).card ≤ 15 := by
    rw [show (6:ℕ).choose 2 + 0 = 15 by decide] at hN
    exact hN
  have hR : ((matched c 2).card:ℝ) ≤ 15 := by exact_mod_cast hN'
  have hb : 0 ≤ 28224/(m:ℝ)^4 := by positivity
  calc
    _ ≤ 2*((matched c 2).card:ℝ)*(28224/(m:ℝ)^4) := H
    _ ≤ 2*15*(28224/(m:ℝ)^4) := mul_le_mul_of_nonneg_right (by linarith) hb
    _ = _ := by ring

theorem typeVI_cost (hm : 0 < m) (c : Fin m → ℤ) (h : ShapeVI c) :
    relationCost m c ≤ 338688/(m:ℝ)^4 := by
  rcases h with ⟨hw,hq,hp,hd⟩
  have H := cost_ten c hm hw
  have hN := two_hit_count c hq
  rw [hp,hd] at hN
  have hN' : (matched c 2).card ≤ 6 := by
    rw [show (3:ℕ).choose 2 + 3 = 6 by decide] at hN
    exact hN
  have hR : ((matched c 2).card:ℝ) ≤ 6 := by exact_mod_cast hN'
  have hb : 0 ≤ 28224/(m:ℝ)^4 := by positivity
  calc
    _ ≤ 2*((matched c 2).card:ℝ)*(28224/(m:ℝ)^4) := H
    _ ≤ 2*6*(28224/(m:ℝ)^4) := mul_le_mul_of_nonneg_right (by linarith) hb
    _ = _ := by ring

private theorem sum_bound (S : Finset (Fin m → ℤ)) (B K : ℝ) (hB : 0 ≤ B)
    (hS : ∀ c ∈ S, relationCost m c ≤ B) (hK : (S.card:ℝ) ≤ K) :
    (∑ c ∈ S, relationCost m c) ≤ K*B := by
  calc
    _ ≤ ∑ _c ∈ S, B := Finset.sum_le_sum hS
    _ = (S.card:ℝ)*B := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hK hB

/-- The pure-cycle class can grow quadratically in m. Its per-relation
cost decays as m⁻⁴, giving the manuscript's first total error term. -/
theorem classI_sum (hm : 0 < m) (S : Finset (Fin m → ℤ))
    (hS : ∀ c ∈ S, ShapeI c) (hN : 25*S.card ≤ m^2) :
    (∑ c ∈ S, relationCost m c) ≤ 56448/(m:ℝ)^2 := by
  have hR : 25*(S.card:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast hN
  have hK : (S.card:ℝ) ≤ (m:ℝ)^2/25 := by linarith
  have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  calc
    _ ≤ ((m:ℝ)^2/25)*(1411200/(m:ℝ)^4) :=
      sum_bound S _ _ (by positivity) (fun c hc => typeI_cost hm c (hS c hc)) hK
    _ = _ := by field_simp [hm0] <;> ring

/-- Types II and V share the same per-relation estimate (one or six relations). -/
theorem classII_sum (hm : 0 < m) (S : Finset (Fin m → ℤ)) (n : ℕ)
    (hS : ∀ c ∈ S, ShapeII c) (hN : S.card ≤ n) :
    (∑ c ∈ S, relationCost m c) ≤ (n:ℝ)*(1451520/(m:ℝ)^3) :=
  sum_bound S _ _ (by positivity) (fun c hc => typeII_cost hm c (hS c hc)) (by exact_mod_cast hN)

/-- Types III and IV share the same estimate (five or at most m relations). -/
theorem classIII_sum (hm : 0 < m) (S : Finset (Fin m → ℤ)) (n : ℕ)
    (hS : ∀ c ∈ S, ShapeIII c) (hN : S.card ≤ n) :
    (∑ c ∈ S, relationCost m c) ≤ (n:ℝ)*(846720/(m:ℝ)^4) :=
  sum_bound S _ _ (by positivity) (fun c hc => typeIII_cost hm c (hS c hc)) (by exact_mod_cast hN)

theorem classVI_sum (hm : 0 < m) (S : Finset (Fin m → ℤ))
    (hS : ∀ c ∈ S, ShapeVI c) (hN : S.card ≤ 1) :
    (∑ c ∈ S, relationCost m c) ≤ 338688/(m:ℝ)^4 := by
  have hK : (S.card:ℝ) ≤ 1 := by exact_mod_cast hN
  simpa using sum_bound S (338688/(m:ℝ)^4) 1 (by positivity)
    (fun c hc => typeVI_cost hm c (hS c hc)) hK

/-- Covering a relation inventory by two classes bounds its cost by their
sum; overlaps are harmless because relationCost is nonnegative. -/
private theorem union_bound (S T : Finset (Fin m → ℤ)) :
    (∑ c ∈ S ∪ T, relationCost m c) ≤
    (∑ c ∈ S, relationCost m c)+(∑ c ∈ T, relationCost m c) := by
  classical
  have hU : S ∪ T = S ∪ (T \ S) := by
    ext c
    simp only [Finset.mem_union,Finset.mem_sdiff]
    tauto
  have hd : Disjoint S (T \ S) := by
    rw [Finset.disjoint_left]
    intro c hc hcs
    exact (Finset.mem_sdiff.mp hcs).2 hc
  rw [hU,Finset.sum_union hd]
  apply add_le_add (le_refl _)
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (show T \ S ⊆ T from fun c hc => (Finset.mem_sdiff.mp hc).1)
    (fun c _ _ => cost_nonneg c)

/-- All six class costs, including conductor 35. The cover and class
cardinalities remain genuine structural obligations. -/
theorem six_class_bound (hm : 0 < m) (R A B C D E F : Finset (Fin m → ℤ))
    (cover : R ⊆ A ∪ B ∪ C ∪ D ∪ E ∪ F)
    (ha : ∀ c ∈ A, ShapeI c) (haN : 25*A.card ≤ m^2)
    (hb : ∀ c ∈ B, ShapeII c) (hbN : B.card ≤ 1)
    (hc : ∀ c ∈ C, ShapeIII c) (hcN : C.card ≤ 5)
    (hd : ∀ c ∈ D, ShapeIII c) (hdN : D.card ≤ m)
    (he : ∀ c ∈ E, ShapeII c) (heN : E.card ≤ 6)
    (hf : ∀ c ∈ F, ShapeVI c) (hfN : F.card ≤ 1) :
    (∑ c ∈ R, relationCost m c) ≤ allTypes m := by
  classical
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg cover
    (fun c _ _ => cost_nonneg c)
  have hAB := union_bound A B
  have hABC := union_bound (A ∪ B) C
  have hABCD := union_bound (A ∪ B ∪ C) D
  have hABCDE := union_bound (A ∪ B ∪ C ∪ D) E
  have hABCDEF := union_bound (A ∪ B ∪ C ∪ D ∪ E) F
  have hA := classI_sum hm A ha haN
  have hB := classII_sum hm B 1 hb hbN
  have hC := classIII_sum hm C 5 hc hcN
  have hD := classIII_sum hm D m hd hdN
  have hE := classII_sum hm E 6 he heN
  have hF := classVI_sum hm F hf hfN
  have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hd' : (m:ℝ)*(846720/(m:ℝ)^4) = 846720/(m:ℝ)^3 := by field_simp [hm0] <;> ring
  rw [hd'] at hD
  have H := aggregate_six (m:ℝ) _ _ _ _ _ _ hA
    (show (∑ c ∈ B, relationCost m c) ≤ 1451520/(m:ℝ)^3 by simpa using hB)
    (show (∑ c ∈ C, relationCost m c) ≤ 4233600/(m:ℝ)^4 by
      calc
        _ ≤ (5:ℝ)*(846720/(m:ℝ)^4) := hC
        _ = _ := by ring)
    hD
    (show (∑ c ∈ E, relationCost m c) ≤ 8709120/(m:ℝ)^3 by
      calc
        _ ≤ (6:ℝ)*(1451520/(m:ℝ)^3) := hE
        _ = _ := by ring)
    hF
  linarith

/-- The sharper three-class estimate when conductor 35 is absent. -/
theorem three_class_bound (hm : 0 < m) (R A B C : Finset (Fin m → ℤ))
    (cover : R ⊆ A ∪ B ∪ C)
    (ha : ∀ c ∈ A, ShapeI c) (haN : 25*A.card ≤ m^2)
    (hb : ∀ c ∈ B, ShapeII c) (hbN : B.card ≤ 1)
    (hc : ∀ c ∈ C, ShapeIII c) (hcN : C.card ≤ 5) :
    (∑ c ∈ R, relationCost m c) ≤ non35 m := by
  classical
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg cover
    (fun c _ _ => cost_nonneg c)
  have hAB := union_bound A B
  have hABC := union_bound (A ∪ B) C
  have hA := classI_sum hm A ha haN
  have hB := classII_sum hm B 1 hb hbN
  have hC := classIII_sum hm C 5 hc hcN
  have H := aggregate_three (m:ℝ) _ _ _ hA
    (show (∑ c ∈ B, relationCost m c) ≤ 1451520/(m:ℝ)^3 by simpa using hB)
    (show (∑ c ∈ C, relationCost m c) ≤ 4233600/(m:ℝ)^4 by
      calc
        _ ≤ (5:ℝ)*(846720/(m:ℝ)^4) := hC
        _ = _ := by ring)
  linarith

end PathUAM.ClassCosts
#print axioms PathUAM.ClassCosts.cost_nonneg
#print axioms PathUAM.ClassCosts.typeI_cost
#print axioms PathUAM.ClassCosts.typeII_cost
#print axioms PathUAM.ClassCosts.typeIII_cost
#print axioms PathUAM.ClassCosts.typeVI_cost
#print axioms PathUAM.ClassCosts.classI_sum
#print axioms PathUAM.ClassCosts.classII_sum
#print axioms PathUAM.ClassCosts.classIII_sum
#print axioms PathUAM.ClassCosts.classVI_sum
#print axioms PathUAM.ClassCosts.six_class_bound
#print axioms PathUAM.ClassCosts.three_class_bound
