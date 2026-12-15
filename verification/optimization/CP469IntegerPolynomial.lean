open Polynomial
open scoped BigOperators
namespace CP469
abbrev Terms := List (ℕ × ℤ)
noncomputable def value : Terms → ℚ[X]
  | [] => 0
  | t::ts => C (t.2 : ℚ) * X^t.1 + value ts
def insert (k : ℕ) (c : ℤ) : Terms → Terms
  | [] => [(k,c)]
  | t::ts =>
      if k=t.1 then (k,c+t.2)::ts
      else if k<t.1 then (k,c)::t::ts
      else t::insert k c ts
def normalize : Terms → Terms
  | [] => []
  | t::ts => if t.2=0 then normalize ts else insert t.1 t.2 (normalize ts)
def zeroCoeffs : Terms → Bool
  | [] => true
  | t::ts => decide (t.2=0) && zeroCoeffs ts
def negTerms : Terms → Terms
  | [] => []
  | t::ts => (t.1,-t.2)::negTerms ts
def shiftMul (k : ℕ) (c : ℤ) : Terms → Terms
  | [] => []
  | t::ts => (k+t.1,c*t.2)::shiftMul k c ts
def mulTerms : Terms → Terms → Terms
  | [], _ => []
  | t::ts, us => shiftMul t.1 t.2 us ++ mulTerms ts us

theorem value_insert (k : ℕ) (c : ℤ) (ts : Terms) :
    value (insert k c ts)=C (c:ℚ)*X^k+value ts := by
  induction ts with
  | nil => simp [insert,value]
  | cons t ts ih =>
    rcases t with ⟨l,d⟩
    by_cases h : k=l
    · subst l
      simp [insert,value,Int.cast_add,map_add] <;> ring
    · by_cases h' : k<l
      · simp [insert,h,h',value]
      · simp [insert,h,h',value,ih] <;> ring

theorem value_normalize (ts : Terms) : value (normalize ts)=value ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : t.2=0
    · simp [normalize,h,value,ih]
    · simp [normalize,h,value,value_insert,ih]

theorem value_zero (ts : Terms) (h : zeroCoeffs ts=true) : value ts=0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have h' : t.2=0 ∧ zeroCoeffs ts=true := by simpa [zeroCoeffs] using h
    simp [value,h'.1,ih h'.2]

theorem value_append (ts us : Terms) : value (ts++us)=value ts+value us := by
  induction ts with
  | nil => simp [value]
  | cons t ts ih => simp [value,ih,add_assoc]

theorem value_neg (ts : Terms) : value (negTerms ts) = -value ts := by
  induction ts with
  | nil => simp [value,negTerms]
  | cons t ts ih => simp [negTerms,value,ih,Int.cast_neg,map_neg] <;> ring

theorem value_shiftMul (k : ℕ) (c : ℤ) (ts : Terms) :
    value (shiftMul k c ts) = (C (c:ℚ)*X^k)*value ts := by
  induction ts with
  | nil => simp [shiftMul,value]
  | cons t ts ih => simp [shiftMul,value,ih,Int.cast_mul,map_mul,pow_add] <;> ring

theorem value_mul (ts us : Terms) : value (mulTerms ts us)=value ts*value us := by
  induction ts with
  | nil => simp [mulTerms,value]
  | cons t ts ih => simp [mulTerms,value,value_append,value_shiftMul,ih] <;> ring

theorem value_ofFn {n : ℕ} (f : Fin n → ℕ × ℤ) :
    value (List.ofFn f)=∑ i, C ((f i).2:ℚ)*X^(f i).1 := by
  induction n with
  | zero => simp [value]
  | succ n ih => rw [List.ofFn_succ, value, Fin.sum_univ_succ, ih]

theorem certificate (lhs col cyc quo : Terms)
    (h : zeroCoeffs (normalize (lhs++negTerms col++negTerms (mulTerms cyc quo)))=true) :
    value lhs=value col+value cyc*value quo := by
  have hz := value_zero _ h
  simp only [value_normalize,value_append,value_neg,value_mul] at hz
  calc
    value lhs = (value lhs + -value col + -(value cyc*value quo)) +
      (value col + value cyc*value quo) := by ring
    _ = _ := by rw [hz,zero_add]
end CP469
