import CP437Generic
open scoped BigOperators
namespace CP442DAG

/-- An indexed finite certificate after specializing the dimension. -/
structure Row (m : ℕ) where
  constant : ℤ
  children : Finset (Fin m)
  weight : Fin m → ℤ

def step {m : ℕ} (rows : Fin m → Row m) (i : Fin m) (f : Fin m → ℤ) : ℤ :=
  (rows i).constant + ∑ j ∈ (rows i).children, (rows i).weight j * f j

def Valid {m : ℕ} (rows : Fin m → Row m) (values : Fin m → ℤ) : Prop :=
  ∀ i, (∀ j ∈ (rows i).children, j.val < i.val) ∧ values i = step rows i values

instance validDecidable {m : ℕ} (rows : Fin m → Row m) (values : Fin m → ℤ) :
    Decidable (Valid rows values) := by
  unfold Valid
  infer_instance

def check {m : ℕ} (rows : Fin m → Row m) (values : Fin m → ℤ) : Bool :=
  decide (Valid rows values)

theorem sound {m : ℕ} (rows : Fin m → Row m) (values actual : Fin m → ℤ)
    (h : check rows values = true) (ha : ∀ i, actual i = step rows i actual)
    (i : Fin m) : actual i = values i := by
  have hv : Valid rows values := of_decide_eq_true h
  apply CP436Prototype.ranked_sound (fun j : Fin m => j.val)
    (fun j => (rows j).children) (step rows) actual values
  · intro s t ht
    exact (hv s).1 t ht
  · intro s f g hfg
    unfold step
    congr 1
    apply Finset.sum_congr rfl
    intro t ht
    rw [hfg t ht]
  · exact ha
  · intro s
    exact (hv s).2

end CP442DAG
#print axioms CP442DAG.sound
