import CP470Core
open Polynomial CP469
namespace CP472
/-- Structural recursion on a counter, with a value-preserving fallback.
The semantic theorem requires no ordering hypothesis or sufficient-counter
assumption; sorted inputs and the length budget are only optimizations. -/
def mergeFuel : ℕ → Terms → Terms → Terms
  | 0, a, b => a ++ b
  | _+1, [], b => b
  | _+1, a, [] => a
  | n+1, x::xs, y::ys =>
      if x.1=y.1 then (x.1,x.2+y.2)::mergeFuel n xs ys
      else if x.1<y.1 then x::mergeFuel n xs (y::ys)
      else y::mergeFuel n (x::xs) ys
def merge (a b : Terms) : Terms := mergeFuel (a.length+b.length) a b
def nonzero : Terms → Terms
  | [] => []
  | t::ts => if t.2=0 then nonzero ts else t::nonzero ts
def mul : Terms → Terms → Terms
  | [], _ => []
  | t::ts, us => merge (shiftMul t.1 t.2 us) (mul ts us)
def check (lhs col cyc quo : Terms) : Bool :=
  zeroCoeffs (merge lhs (merge (negTerms (nonzero col)) (negTerms (mul cyc quo))))

theorem value_mergeFuel (n : ℕ) (a b : Terms) :
    value (mergeFuel n a b)=value a+value b := by
  induction n generalizing a b with
  | zero => exact value_append a b
  | succ n ih =>
    cases a with
    | nil => simp [mergeFuel,value]
    | cons x xs =>
      cases b with
      | nil => simp [mergeFuel,value]
      | cons y ys =>
        rcases x with ⟨k,c⟩
        rcases y with ⟨l,d⟩
        by_cases h : k=l
        · subst l
          simp [mergeFuel,value,ih,Int.cast_add,map_add] <;> ring
        · by_cases h' : k<l
          · simp [mergeFuel,h,h',value,ih] <;> ring
          · simp [mergeFuel,h,h',value,ih] <;> ring

theorem value_merge (a b : Terms) : value (merge a b)=value a+value b :=
  value_mergeFuel _ _ _

theorem value_nonzero (ts : Terms) : value (nonzero ts)=value ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : t.2=0
    · simp [nonzero,value,h,ih]
    · simp [nonzero,value,h,ih]

theorem value_mul (ts us : Terms) : value (mul ts us)=value ts*value us := by
  induction ts with
  | nil => simp [mul,value]
  | cons t ts ih => simp [mul,value,value_merge,value_shiftMul,ih] <;> ring

theorem certificate (lhs col cyc quo : Terms)
    (h : check lhs col cyc quo=true) :
    value lhs=value col+value cyc*value quo := by
  have hz : value (merge lhs (merge (negTerms (nonzero col)) (negTerms (mul cyc quo))))=0 :=
    value_zero _ h
  simp only [value_merge,value_neg,value_nonzero,value_mul] at hz
  calc
    value lhs = (value lhs + (-value col + -(value cyc*value quo))) +
      (value col + value cyc*value quo) := by ring
    _ = _ := by rw [hz,zero_add]
end CP472
#print axioms CP472.value_mergeFuel
#print axioms CP472.value_merge
#print axioms CP472.value_nonzero
#print axioms CP472.value_mul
#print axioms CP472.certificate
