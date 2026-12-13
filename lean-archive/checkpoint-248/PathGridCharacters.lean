import PathUAM.PathPhaseHaar
import Mathlib.Analysis.Fourier.AddCircleMulti

/-! Stone-Weierstrass for the actual closed phase group, using integer
characters restricted from the ambient finite torus. The construction
follows the pinned Mathlib mFourierSubalgebra argument. -/
noncomputable section
open Set
open scoped BigOperators
namespace PathUAM.GridCharacters
variable {m : ℕ} (a : Fin m → ℝ)

def monomial (v : Fin m → ℤ) : C(Phase.group a, ℂ) where
  toFun z := (Phase.char v z.val : ℂ)
  continuous_toFun := by unfold Phase.char; fun_prop

theorem monomial_zero : monomial a 0 = 1 := by
  ext z
  simp [monomial, Phase.char]

theorem monomial_add (u v : Fin m → ℤ) :
    monomial a (u+v) = monomial a u * monomial a v := by
  ext z
  simp [monomial, Phase.char, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

theorem monomial_neg (v : Fin m → ℤ) :
    monomial a (-v) = star (monomial a v) := by
  ext z
  simp [monomial, Phase.char, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib,
    Circle.coe_inv_eq_conj, ContinuousMap.star_apply]

theorem monomial_single (i : Fin m) (z : Phase.group a) :
    monomial a (Pi.single i 1) z = (z.val i : ℂ) := by
  classical
  change (Phase.char (Pi.single i 1) z.val : ℂ) = _
  unfold Phase.char
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

def characterAlgebra : StarSubalgebra ℂ C(Phase.group a, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range (monomial a))
  star_mem' := by
    change Algebra.adjoin ℂ (range (monomial a)) ≤
      star (Algebra.adjoin ℂ (range (monomial a)))
    refine Algebra.adjoin_le ?_
    rintro _ ⟨v,rfl⟩
    refine Algebra.subset_adjoin ⟨-v, ?_⟩
    rw [monomial_neg]

theorem algebra_span :
    (characterAlgebra a).toSubalgebra.toSubmodule =
      Submodule.span ℂ (range (monomial a)) := by
  apply Algebra.adjoin_eq_span_of_subset
  refine .trans (fun x ↦ Submonoid.closure_induction (fun _ ↦ id) ⟨0, ?_⟩ ?_)
    Submodule.subset_span
  · exact monomial_zero a
  · rintro _ _ _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨u+v,monomial_add a u v⟩

theorem separates : (characterAlgebra a).SeparatesPoints := by
  classical
  intro x y hxy
  have hval : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
  rw [Ne,funext_iff,not_forall] at hval
  obtain ⟨i,hi⟩ := hval
  refine ⟨_,⟨monomial a (Pi.single i 1),Algebra.subset_adjoin ⟨_,rfl⟩,rfl⟩,?_⟩
  dsimp only
  rw [monomial_single,monomial_single]
  exact fun h => hi (Subtype.ext h)

theorem span_dense :
    (Submodule.span ℂ (range (monomial a))).topologicalClosure = ⊤ := by
  rw [← algebra_span]
  exact congrArg (Subalgebra.toSubmodule ∘ StarSubalgebra.toSubalgebra)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
      (separates a))

end PathUAM.GridCharacters
#print axioms PathUAM.GridCharacters.monomial_zero
#print axioms PathUAM.GridCharacters.monomial_add
#print axioms PathUAM.GridCharacters.monomial_neg
#print axioms PathUAM.GridCharacters.monomial_single
#print axioms PathUAM.GridCharacters.algebra_span
#print axioms PathUAM.GridCharacters.separates
#print axioms PathUAM.GridCharacters.span_dense
