import PathUAM.PathZZZZZZZZZZZZZZZZZZZZZZZZZZZPrimePartition

/-! DP I §§3.3–3.4: transport a genuine localized cyclotomic sum to
its entire two-prime coset array, including zero coordinates. This
module makes no assertion yet about the subsequent six-class counts. -/
namespace PathUAM.CosetArrayTransport
open scoped BigOperators
open OddCyclicLift BlockLocalization OddMoments

/-- Every point of a coset has a unique exponent in the smaller cycle. -/
def embed (n g d r : ℕ) (hn : n=g*d) (hr : r<g) (i : Fin d) : Fin n :=
  ⟨r+g*i.val,by
    have hi := Nat.mul_lt_mul_of_pos_left i.isLt (show 0<g by omega)
    have h := Nat.mul_le_mul_left g (show i.val+1≤d by omega)
    rw [Nat.mul_add,mul_one] at h
    omega⟩

theorem embed_injective (n g d r : ℕ) (hn : n=g*d) (hr : r<g) :
    Function.Injective (embed n g d r hn hr) := by
  intro i j h
  apply Fin.ext
  have he := congrArg Fin.val h
  change r+g*i.val = r+g*j.val at he
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0<g) (by omega)

theorem embed_residue (n g d r : ℕ) (hn : n=g*d) (hr : r<g) (i : Fin d) :
    (embed n g d r hn hr i).val % g = r := by
  change (r+g*i.val)%g = r
  simp [Nat.add_mod, Nat.mod_eq_of_lt hr]

theorem embed_surjective_on (n g d r : ℕ) (hn : n=g*d) (hr : r<g)
    (j : Fin n) (hj : j.val%g=r) : ∃ i : Fin d, embed n g d r hn hr i=j := by
  have hg : 0<g := by omega
  have h := Nat.div_add_mod j.val g
  rw [hj] at h
  have hlt : j.val/g<d := by
    by_contra! hge
    have hm := Nat.mul_le_mul_left g hge
    have hjlt := j.isLt
    rw [← hn] at hm
    omega
  refine ⟨⟨j.val/g,hlt⟩,Fin.ext ?_⟩
  change r+g*(j.val/g)=j.val
  calc
    r+g*(j.val/g) = g*(j.val/g)+r := Nat.add_comm _ _
    _ = j.val := h

/-- A coset sum in the ambient cyclic group equals an unrestricted sum
on the smaller cycle. Works for weights, charges, support indicators,
and complex root terms alike. -/
theorem coset_sum {G : Type*} [AddCommMonoid G] (n g d r : ℕ)
    (hn : n=g*d) (hr : r<g) (f : Fin n → G) :
    (∑ j : Fin n, if j.val%g=r then f j else 0) =
      ∑ i : Fin d, f (embed n g d r hn hr i) := by
  classical
  let E := embed n g d r hn hr
  have hset : Finset.univ.filter (fun j : Fin n => j.val%g=r) =
      (Finset.univ : Finset (Fin d)).image E := by
    ext j
    constructor
    · intro hj
      obtain ⟨i,hi⟩ := embed_surjective_on n g d r hn hr j (Finset.mem_filter.mp hj).2
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩
    · intro hj
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,embed_residue n g d r hn hr i⟩
  rw [← Finset.sum_filter,hset,Finset.sum_image]
  intro i _ j _ he
  exact embed_injective n g d r hn hr he

/-- Root terms outside the support contribute zero. -/
theorem extend_coset (m : ℕ) (c : Fin m → ℤ) (g r : ℕ) :
    (∑ j : Fin (2*m+1), if j.val%g=r then term m c j else 0) =
      ∑ j ∈ support m c, if j.val%g=r then term m c j else 0 := by
  classical
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  have h0 : lift m c j=0 := by
    by_contra h
    exact hj ((mem_support m c j).mpr h)
  simp [term,h0]

/-- The genuine zero sum on an ambient coset produces a zero evaluation
at the primitive root of the reduced conductor. The constant root phase
is cancelled, rather than silently removed. -/
theorem reduced_zero (m : ℕ) (c : Fin m → ℤ) (g d r : ℕ)
    (hn : 2*m+1=g*d) (hr : r<g)
    (hz : (∑ j ∈ support m c, if j.val%g=r then term m c j else 0)=0) :
    (∑ i : Fin d, (lift m c (embed (2*m+1) g d r hn hr i) : ℂ)*
        ((root m)^g)^i.val)=0 := by
  have h := hz
  rw [← extend_coset m c g r, coset_sum (2*m+1) g d r hn hr] at h
  have hroot : root m ≠ 0 := Complex.exp_ne_zero _
  have hfactor : (∑ i : Fin d, term m c (embed (2*m+1) g d r hn hr i)) =
      (root m)^r * ∑ i : Fin d, (lift m c (embed (2*m+1) g d r hn hr i) : ℂ)*
        ((root m)^g)^i.val := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change _ * (root m)^(r+g*i.val) = _
    rw [pow_add,pow_mul]
    ring
  rw [hfactor] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hroot)

/-- Apply the already certified two-prime kernel theorem to the actual
coset, not to a separately postulated additive matrix. -/
theorem additive_coset (m : ℕ) (c : Fin m → ℤ) (g p q r : ℕ)
    [NeZero p] [NeZero q] (hp : p.Prime) (hq : q.Prime) (hc : p.Coprime q)
    (hn : 2*m+1=g*(p*q)) (hr : r<g)
    (hw : IsPrimitiveRoot ((root m)^g) (p*q))
    (hz : (∑ j ∈ support m c, if j.val%g=r then term m c j else 0)=0) :
    ∃ a : Fin p → ℤ, ∃ b : Fin q → ℤ, ∀ i j,
      lift m c (embed (2*m+1) g (p*q) r hn hr (ResidueCoordinates.index p q (i,j))) =
        a i+b j := by
  exact (ResidueCoordinates.cyclic_kernel_iff p q hp hq hc hw
    (fun i => lift m c (embed (2*m+1) g (p*q) r hn hr i))).mp
      (reduced_zero m c g (p*q) r hn hr hz)

/-- The same coordinate change transports any additive statistic of the
integer coefficients, without any dependence on the root evaluation. -/
theorem statistic_coset {G : Type*} [AddCommMonoid G] (m : ℕ) (c : Fin m → ℤ)
    (g p q r : ℕ) [NeZero p] [NeZero q] (hc : p.Coprime q)
    (hn : 2*m+1=g*(p*q)) (hr : r<g) (F : ℤ → G) :
    (∑ j : Fin (2*m+1), if j.val%g=r then F (lift m c j) else 0) =
    ∑ i : Fin p, ∑ j : Fin q,
      F (lift m c (embed (2*m+1) g (p*q) r hn hr (ResidueCoordinates.index p q (i,j)))) := by
  classical
  rw [coset_sum (2*m+1) g (p*q) r hn hr]
  let E := Equiv.ofBijective _ (ResidueCoordinates.index_bijective p q hc)
  rw [← E.sum_comp (fun t => F (lift m c (embed (2*m+1) g (p*q) r hn hr t))),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rfl

#print axioms embed_injective
#print axioms embed_residue
#print axioms embed_surjective_on
#print axioms coset_sum
#print axioms extend_coset
#print axioms reduced_zero
#print axioms additive_coset
#print axioms statistic_coset
end PathUAM.CosetArrayTransport
