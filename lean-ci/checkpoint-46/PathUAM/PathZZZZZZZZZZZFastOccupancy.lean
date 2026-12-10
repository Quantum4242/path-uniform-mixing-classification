import PathUAM.PathZZZZZZZZZZQ35Relations

/-! A pruned exact occupancy recurrence. The guards are proved necessary
for a nonzero count, so kernel evaluation never uses an approximate test. -/
namespace PathUAM.FastOccupancy
open scoped BigOperators

def cost : List ℤ → ℕ
  | [] => 0
  | d::l => d.natAbs + cost l

def viable (l : List ℤ) (p n : ℕ) : Prop :=
  cost l ≤ p+n ∧ l.sum + (p : ℤ) = (n : ℤ)

instance (l : List ℤ) (p n : ℕ) : Decidable (viable l p n) := by
  unfold viable
  infer_instance

private theorem head_cost (d : ℤ) (a b : ℕ) (h : d + (a : ℤ) - (b : ℤ) = 0) :
    d.natAbs ≤ a+b := by
  by_cases hd : 0 ≤ d
  · have he := Int.natAbs_of_nonneg hd
    omega
  · have he := Int.ofNat_natAbs_of_nonpos (show d ≤ 0 by omega)
    omega

/-- The integer occupancy count vanishes outside its length and charge budget. -/
theorem ways_zero (l : List ℤ) (p n : ℕ) (h : ¬ viable l p n) : Q25.ways l p n = 0 := by
  induction l generalizing p n with
  | nil =>
    by_cases hp : p=0 <;> by_cases hn : n=0 <;> simp_all [Q25.ways,viable,cost]
  | cons d l ih =>
    rw [Q25.ways]
    apply Finset.sum_eq_zero; intro a ha
    apply Finset.sum_eq_zero; intro b hb
    split
    next hd =>
      have hap : a ≤ p := by have := Finset.mem_range.mp ha; omega
      have hbn : b ≤ n := by have := Finset.mem_range.mp hb; omega
      have hcost := head_cost d a b hd
      have ht : ¬ viable l (p-a) (n-b) := by
        intro hv
        rcases hv with ⟨hl,hq⟩
        apply h
        change d.natAbs + cost l ≤ p+n ∧ d+l.sum+(p:ℤ)=(n:ℤ)
        constructor <;> omega
      rw [ih _ _ ht, mul_zero]
    next => rfl

def fastWays : List ℤ → ℕ → ℕ → ℕ
  | [],p,n => if p=0 ∧ n=0 then 1 else 0
  | d::l,p,n => if viable (d::l) p n then
      ∑ a ∈ Finset.range (p+1), ∑ b ∈ Finset.range (n+1),
        if d + (a:ℤ) - (b:ℤ) = 0 then p.choose a * n.choose b * fastWays l (p-a) (n-b) else 0
      else 0

/-- Pruning does not change the count at any dimension or degree. -/
theorem fastWays_eq (l : List ℤ) (p n : ℕ) : fastWays l p n = Q25.ways l p n := by
  induction l generalizing p n with
  | nil => rfl
  | cons d l ih =>
    by_cases h : viable (d::l) p n
    · simp only [fastWays,if_pos h,Q25.ways,ih]
    · rw [fastWays,if_neg h,ways_zero _ _ _ h]

end PathUAM.FastOccupancy
#print axioms PathUAM.FastOccupancy.ways_zero
#print axioms PathUAM.FastOccupancy.fastWays_eq
