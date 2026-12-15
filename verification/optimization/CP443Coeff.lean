import Mathlib

namespace CP443Coeff

/-- Coefficients in ascending order. No trusted computation or native reduction. -/
def eval (n : ℤ) : List ℤ → ℤ
  | [] => 0
  | x::xs => x + n * eval n xs

def add : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x::xs, y::ys => (x+y)::add xs ys

def scale (a : ℤ) (xs : List ℤ) : List ℤ := xs.map (a * ·)

def affine (a b : ℤ) (xs : List ℤ) : List ℤ :=
  add (scale a xs) (0 :: scale b xs)

theorem eval_add (n : ℤ) (xs ys : List ℤ) :
    eval n (add xs ys) = eval n xs + eval n ys := by
  induction xs generalizing ys with
  | nil => simp [add, eval]
  | cons x xs ih =>
    cases ys with
    | nil => simp [add, eval]
    | cons y ys => simp only [add, eval, ih]; ring

theorem eval_scale (n a : ℤ) (xs : List ℤ) :
    eval n (scale a xs) = a * eval n xs := by
  induction xs with
  | nil => simp [scale, eval]
  | cons x xs ih =>
    change a*x + n*eval n (scale a xs) = a*(x+n*eval n xs)
    rw [ih]
    ring

theorem eval_affine (n a b : ℤ) (xs : List ℤ) :
    eval n (affine a b xs) = (a+b*n)*eval n xs := by
  simp only [affine, eval_add, eval_scale, eval]
  ring

def zeroCheck : List ℤ → Bool
  | [] => true
  | x::xs => (x == 0) && zeroCheck xs

def equalPadded : List ℤ → List ℤ → Bool
  | [], ys => zeroCheck ys
  | xs, [] => zeroCheck xs
  | x::xs, y::ys => (x == y) && equalPadded xs ys

theorem eval_zero (n : ℤ) (xs : List ℤ) (h : zeroCheck xs = true) :
    eval n xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hh : x=0 ∧ zeroCheck xs=true := by simpa [zeroCheck] using h
    simp [eval, hh.1, ih hh.2]

theorem eval_eq (n : ℤ) (xs ys : List ℤ) (h : equalPadded xs ys = true) :
    eval n xs = eval n ys := by
  induction xs generalizing ys with
  | nil =>
    have hz : zeroCheck ys=true := by simpa [equalPadded] using h
    simpa [eval] using (eval_zero n ys hz).symm
  | cons x xs ih =>
    cases ys with
    | nil =>
      have hz : zeroCheck (x::xs)=true := by simpa [equalPadded] using h
      simpa [eval] using eval_zero n (x::xs) hz
    | cons y ys =>
      have hh : x=y ∧ equalPadded xs ys=true := by simpa [equalPadded] using h
      simp [eval, hh.1, ih ys hh.2]

abbrev Edge := ℕ × ℤ × ℤ
structure Row where
  constant : ℤ
  edges : List Edge
  value : List ℤ

def rhs (values : ℕ → List ℤ) : List Edge → List ℤ
  | [] => []
  | e::es => add (affine e.2.1 e.2.2 (values e.1)) (rhs values es)

def evalRhs (n : ℤ) (values : ℕ → List ℤ) : List Edge → ℤ
  | [] => 0
  | e::es => (e.2.1+e.2.2*n)*eval n (values e.1) + evalRhs n values es

theorem eval_rhs (n : ℤ) (values : ℕ → List ℤ) (edges : List Edge) :
    eval n (rhs values edges) = evalRhs n values edges := by
  induction edges with
  | nil => rfl
  | cons e es ih => simp only [rhs, evalRhs, eval_add, eval_affine, ih]

def checkRow (values : ℕ → List ℤ) (i : ℕ) (row : Row) : Bool :=
  row.edges.all (fun e => decide (e.1 < i)) &&
    equalPadded row.value (add [row.constant] (rhs values row.edges))

theorem local_sound (n : ℤ) (values : ℕ → List ℤ) (i : ℕ) (row : Row)
    (h : checkRow values i row = true) :
    eval n row.value = row.constant + evalRhs n values row.edges := by
  have he : equalPadded row.value (add [row.constant] (rhs values row.edges)) = true := by
    simp only [checkRow, Bool.and_eq_true] at h
    exact h.2
  rw [eval_eq n _ _ he, eval_add, eval_rhs]
  simp [eval]

end CP443Coeff
#print axioms CP443Coeff.eval_add
#print axioms CP443Coeff.eval_scale
#print axioms CP443Coeff.eval_affine
#print axioms CP443Coeff.eval_zero
#print axioms CP443Coeff.eval_eq
#print axioms CP443Coeff.eval_rhs
#print axioms CP443Coeff.local_sound
