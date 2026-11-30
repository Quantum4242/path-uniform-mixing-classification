import PathUAM.PathSupportBound
import PathUAM.PathLocalization

namespace PathUAM.ThreePrimeSupport
open scoped BigOperators

def Additive {I J : Type*} (B : I → J → ℤ) : Prop :=
  ∃ a : I → ℤ, ∃ b : J → ℤ, ∀ i j, B i j = a i + b j

/-- Two equivalence relations covering every pair force one of the
relations to be universal. Used here on differences of parallel slices. -/
private theorem equivalence_cover {I : Type*} (R S : I → I → Prop)
    (hr : Equivalence R) (hs : Equivalence S) (cover : ∀ i j, R i j ∨ S i j) :
    (∀ i j, R i j) ∨ (∀ i j, S i j) := by
  classical
  by_cases h : ∀ i j, R i j
  · exact Or.inl h
  push Not at h
  obtain ⟨u,v,huv⟩ := h
  have key (x : I) : S u x := by
    by_cases hux : R u x
    · have hvx : ¬ R v x := fun h => huv (hr.trans hux (hr.symm h))
      exact hs.trans ((cover u v).resolve_left huv) ((cover v x).resolve_left hvx)
    · exact (cover u x).resolve_left hux
  exact Or.inr (fun i j => hs.trans (hs.symm (key i)) (key j))

private def Flat {I J T : Type*} (A : I → J → T → ℤ) (k l : T) : Prop :=
  ∀ i i' j, A i j k - A i j l = A i' j k - A i' j l

private theorem flat_equiv {I J T : Type*} (A : I → J → T → ℤ) : Equivalence (Flat A) := by
  constructor
  · intro k i i' j; simp
  · intro k l h i i' j
    have := h i i' j
    omega
  · intro k l t h g i i' j
    have := h i i' j
    have := g i i' j
    omega

private theorem flat_split {I J T : Type*} [Nonempty I] [Nonempty T]
    (A : I → J → T → ℤ) (h : ∀ k l, Flat A k l) (j : J) :
    Additive (fun i k => A i j k) := by
  let t := Classical.choice (inferInstance : Nonempty T)
  let x := Classical.choice (inferInstance : Nonempty I)
  refine ⟨fun i => A i j t, fun k => A x j k - A x j t, ?_⟩
  intro i k
  have he := h k t i x j
  change A i j k = A i j t + (A x j k - A x j t)
  omega

/-- For a genuine zero relation on three prime factors, either every
section perpendicular to one axis is a two-prime kernel array, or there
are at least p+q+r-4 occupied positions. Additivity is exactly the
two-prime evaluation kernel (RelativeCyclotomic.two_prime_kernel_iff). -/
theorem bound_or_split (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p.Coprime q) (hc : (p*q).Coprime r)
    (K L : Type*) [Field K] [CharZero K] [IsCyclotomicExtension {p*q} ℚ K]
    [Field L] [Algebra K L] {u : K} {v : L} (hu : IsPrimitiveRoot u (p*q))
    (hv : IsPrimitiveRoot v r) (A : Fin p → Fin q → Fin r → ℤ)
    (hz : (∑ k, algebraMap K L (∑ j, ∑ i, (A i j k : K) * u ^ (q*i.val+p*j.val)) * v^k.val) = 0) :
    (∀ k, Additive (fun i j => A i j k)) ∨
    (∀ j, Additive (fun i k => A i j k)) ∨
    (∀ i, Additive (fun j k => A i j k)) ∨
    p+q+r ≤ (∑ k, ∑ i, ∑ j, if A i j k = 0 then 0 else 1) + 4 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have : Fact r.Prime := ⟨hr⟩
  have equal := (PathUAM.RelativeCyclotomic.prime_slices (p*q) r hr hc K L hv _).mp hz
  let cost (k : Fin r) := ∑ i, ∑ j, if A i j k = 0 then 0 else 1
  by_cases empty : ∃ l, ∀ i j, A i j l = 0
  · obtain ⟨l,hl⟩ := empty
    left
    intro k
    apply (PathUAM.RelativeCyclotomic.two_prime_kernel_iff p q hp hq hpq hu _).mp
    simpa [hl] using equal k l
  push Not at empty
  right
  let B := fun j i k => A i j k
  by_cases good : ∀ k l, Flat A k l ∨ Flat B k l
  · obtain h|h := equivalence_cover _ _ (flat_equiv A) (flat_equiv B) good
    · exact Or.inl (flat_split A h)
    · exact Or.inr (Or.inl (flat_split B h))
  push Not at good
  obtain ⟨k,l,hk,hl⟩ := good
  have hkl : k ≠ l := by rintro rfl; exact hk ((flat_equiv A).refl k)
  let D := fun i j => A i j k - A i j l
  have vanish : (∑ j, ∑ i, (D i j : K) * u^(q*i.val+p*j.val)) = 0 := by
    simp only [D, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
    exact equal k l
  unfold Flat at hk hl
  push Not at hk hl
  have lower := PathUAM.SupportBound.two_prime p q hp hq hpq hu D vanish hk hl
  have pair : (∑ i, ∑ j, if D i j = 0 then 0 else 1) ≤ cost k + cost l := by
    unfold cost
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    by_cases h1 : A i j k = 0 <;> by_cases h2 : A i j l = 0 <;> simp [D,h1,h2]; split <;> decide
  have nonempty (z : Fin r) : 1 ≤ cost z := by
    obtain ⟨i,j,hij⟩ := empty z
    have h1 := Finset.single_le_sum (f := fun j => if A i j z = 0 then 0 else 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h2 := Finset.single_le_sum (f := fun i => ∑ j, if A i j z = 0 then 0 else 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact (by simpa [hij] using h1 : 1 ≤ _).trans h2
  let S := (Finset.univ : Finset (Fin r)).erase k
  have hmem : l ∈ S := Finset.mem_erase.mpr ⟨hkl.symm,Finset.mem_univ _⟩
  have rest := Finset.sum_le_sum (s := S.erase l) (fun z _ => nonempty z)
  have eq1 := Finset.sum_erase_add (Finset.univ : Finset (Fin r)) cost (Finset.mem_univ k)
  have eq2 := Finset.sum_erase_add S cost hmem
  have hc1 := Finset.card_erase_add_one (Finset.mem_univ k)
  have hc2 := Finset.card_erase_add_one hmem
  simp only [Finset.card_univ,Fintype.card_fin] at hc1
  change S.card + 1 = r at hc1
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at rest
  change (∑ x ∈ S, cost x) + cost k = _ at eq1
  right; right
  change p+q+r ≤ (∑ x, cost x) + 4
  omega

private theorem fiber_contradiction {T J L : Type*} [Fintype T] [DecidableEq T]
    [DecidableEq J] [Field L] (s : Finset T) (f : T → L) (label : T → J)
    (hm : PathUAM.Localization.MinimalZero f s)
    (hout : ∀ t ∉ s, f t = 0) (vary : ∃ a ∈ s, ∃ b ∈ s, label a ≠ label b)
    (zero : ∀ j, (∑ t, if label t = j then f t else 0) = 0) : False := by
  classical
  obtain ⟨a,ha,b,hb,hab⟩ := vary
  let t := s.filter (fun x => label x = label a)
  have hss : t ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset .., by
    intro he
    have hbt : b ∈ t := he ▸ hb
    exact hab (Finset.mem_filter.mp hbt).2.symm⟩
  apply hm.2.2 _ hss ⟨a,Finset.mem_filter.mpr ⟨ha,rfl⟩⟩
  change (∑ x ∈ s.filter _, f x) = 0
  rw [Finset.sum_filter]
  apply Eq.trans _ (zero (label a))
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  simp [hout i hi]

/-- A common slice value of a minimal relation is nonzero if the
support occupies at least two fibers. The external root factor is kept
explicit; this supplies the nonzero-common-value step for conductor 385. -/
theorem common_fiber_nonzero {T J L : Type*} [Fintype T] [DecidableEq T]
    [DecidableEq J] [Field L] (s : Finset T) (f : T → L) (label : T → J)
    (hm : PathUAM.Localization.MinimalZero f s)
    (hout : ∀ t ∉ s, f t = 0)
    (vary : ∃ a ∈ s, ∃ b ∈ s, label a ≠ label b)
    (value factor : J → L)
    (he : ∀ j, (∑ t, if label t = j then f t else 0) = value j * factor j)
    (common : ∀ j k, value j = value k) (j : J) : value j ≠ 0 := by
  intro hz
  apply fiber_contradiction s f label hm hout vary
  intro k
  rw [he, common k j, hz, zero_mul]

private theorem additive_eval {I J L : Type*} [Fintype I] [Fintype J] [Field L]
    (x : I → L) (y : J → L) (hx : ∑ i, x i = 0) (hy : ∑ j, y j = 0)
    (A : I → J → ℤ) (ha : Additive A) :
    (∑ i, ∑ j, (A i j : L)*x i*y j) = 0 := by
  obtain ⟨a,b,h⟩ := ha
  have hrow (i : I) : (∑ j, ((a i : L) * x i) * y j) = 0 := by
    rw [← Finset.mul_sum, hy, mul_zero]
  have hcol (j : J) : (∑ i, ((b j : L) * y j) * x i) = 0 := by
    rw [← Finset.mul_sum, hx, mul_zero]
  have hcomm :
      (∑ i, ∑ j, ((b j : L) * x i) * y j) =
      ∑ j, ∑ i, ((b j : L) * y j) * x i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    exact mul_right_comm _ _ _
  calc
    (∑ i, ∑ j, (A i j : L) * x i * y j) =
        (∑ i, ∑ j, ((a i : L) * x i) * y j) +
        (∑ i, ∑ j, ((b j : L) * x i) * y j) := by
      simp only [h, Int.cast_add, add_mul, Finset.sum_add_distrib]
    _ = 0 := by
      rw [hcomm]
      simp only [hrow, hcol, Finset.sum_const_zero, add_zero]

/-- For a minimal relation whose support varies in each coordinate,
the three-prime support bound holds without a splitting alternative. -/
theorem minimal_bound (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p.Coprime q) (hc : (p*q).Coprime r)
    (K L : Type*) [Field K] [CharZero K] [IsCyclotomicExtension {p*q} ℚ K]
    [Field L] [Algebra K L] {u : K} {v : L} (hu : IsPrimitiveRoot u (p*q))
    (hv : IsPrimitiveRoot v r) (A : Fin p → Fin q → Fin r → ℤ)
    (s : Finset (Fin p × Fin q × Fin r)) (hs : ∀ t ∉ s, A t.1 t.2.1 t.2.2 = 0)
    (hm : PathUAM.Localization.MinimalZero (fun t : Fin p × Fin q × Fin r =>
      (A t.1 t.2.1 t.2.2 : L) * algebraMap K L ((u^q)^t.1.val) *
      algebraMap K L ((u^p)^t.2.1.val) * v^t.2.2.val) s)
    (h1 : ∃ a ∈ s, ∃ b ∈ s, a.1 ≠ b.1)
    (h2 : ∃ a ∈ s, ∃ b ∈ s, a.2.1 ≠ b.2.1)
    (h3 : ∃ a ∈ s, ∃ b ∈ s, a.2.2 ≠ b.2.2) :
    p+q+r ≤ (∑ k, ∑ i, ∑ j, if A i j k = 0 then 0 else 1) + 4 := by
  classical
  let X (i : Fin p) := algebraMap K L ((u^q)^i.val)
  let Y (j : Fin q) := algebraMap K L ((u^p)^j.val)
  let Z (k : Fin r) := v^k.val
  let f (t : Fin p × Fin q × Fin r) := (A t.1 t.2.1 t.2.2 : L)*X t.1*Y t.2.1*Z t.2.2
  have outside (t) (ht : t ∉ s) : f t = 0 := by simp [f,hs t ht]
  have hsum : ∑ t, f t = 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => outside i hi)]
    exact hm.2.1
  have geom {n : ℕ} {w : L} (hw : IsPrimitiveRoot w n) (hn : 1 < n) :
      (∑ i : Fin n, w^i.val) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => w^i), hw.geom_sum_eq_zero hn]
  have hu' := hu.map_of_injective (algebraMap K L).injective
  have sx : ∑ i, X i = 0 := by
    simp only [X,map_pow]
    exact geom (IsPrimitiveRoot.pow (Nat.mul_pos hp.pos hq.pos) hu' (Nat.mul_comm ..)) hp.one_lt
  have sy : ∑ j, Y j = 0 := by
    simp only [Y,map_pow]
    exact geom (IsPrimitiveRoot.pow (Nat.mul_pos hp.pos hq.pos) hu' rfl) hq.one_lt
  have sz : ∑ k, Z k = 0 := geom hv hr.one_lt
  have hz : (∑ k, algebraMap K L (∑ j, ∑ i, (A i j k : K) * u^(q*i.val+p*j.val)) * v^k.val) = 0 := by
    simp only [map_sum, Finset.sum_mul, map_mul, map_intCast, pow_add, pow_mul]
    simp only [Fintype.sum_prod_type, f, X, Y, Z] at hsum
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin r))) (t := (Finset.univ : Finset (Fin p)))]
    rw [Finset.sum_comm]
    simpa only [mul_assoc] using hsum
  rcases bound_or_split p q r hp hq hr hpq hc K L hu hv A hz with h|h|h|h
  · exfalso
    apply fiber_contradiction s f (fun t => t.2.2) hm outside h3
    intro k
    simp only [Fintype.sum_prod_type, Finset.sum_ite_eq', Finset.mem_univ, ite_true, f]
    simpa only [← Finset.sum_mul, zero_mul] using congrArg (· * Z k)
      (additive_eval X Y sx sy _ (h k))
  · exfalso
    apply fiber_contradiction s f (fun t => t.2.1) hm outside h2
    intro j
    simp only [Fintype.sum_prod_type, f, ← Finset.ite_sum_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simpa only [← Finset.sum_mul, zero_mul, mul_right_comm _ (Y j)] using congrArg (· * Y j)
      (additive_eval X Z sx sz _ (h j))
  · exfalso
    apply fiber_contradiction s f Prod.fst hm outside h1
    intro i
    simp only [Fintype.sum_prod_type, f, ← Finset.ite_sum_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simpa only [← Finset.sum_mul, zero_mul, mul_right_comm _ (X i)] using congrArg (· * X i)
      (additive_eval Y Z sy sz _ (h i))
  · exact h

#print axioms minimal_bound
#print axioms common_fiber_nonzero
end PathUAM.ThreePrimeSupport
#print axioms PathUAM.ThreePrimeSupport.bound_or_split


