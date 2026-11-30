import PathUAM.PathZConductorBridge
import PathUAM.PathThreePrimeSupport

/-! # Closing the signed conductor-385 slice argument

A singleton slice and its reflected slice have equal value. The verified
35-kernel support gap forces them to be identical. This simultaneously
locates the singleton at the origin and rules out antisymmetry, without
using complex conjugation. The remaining sign is removed by multiplication
by ±1. All hypotheses are explicit; normalization from the original path
spectrum is a separate theorem obligation.
-/
namespace PathUAM.Conductor385Closure
open scoped BigOperators
open PathUAM.Conductor385 PathUAM.ConductorBridge PathUAM.SupportGap

abbrev Cube := Fin 11 → Array35

/-- Inversion of a residue coordinate, represented in the standard range. -/
def reflect (n : ℕ) [NeZero n] (i : Fin n) : Fin n :=
  ⟨(n - i.val) % n, Nat.mod_lt _ (NeZero.pos n)⟩

private theorem reflect5_inv : Function.Involutive (reflect 5) := by
  intro i
  fin_cases i <;> decide

private theorem reflect7_inv : Function.Involutive (reflect 7) := by
  intro i
  fin_cases i <;> decide

private theorem reflect5_fixed (i : Fin 5) : reflect 5 i = i → i = 0 := by
  fin_cases i <;> decide

private theorem reflect7_fixed (i : Fin 7) : reflect 7 i = i → i = 0 := by
  fin_cases i <;> decide

private def support (A : Array35) : Finset (Fin 5 × Fin 7) :=
  Finset.univ.filter (fun t => A t.1 t.2 ≠ 0)

private theorem mem_support (A : Array35) (i : Fin 5) (j : Fin 7) :
    (i,j) ∈ support A ↔ A i j ≠ 0 := by
  simp [support]

private theorem support_card (A : Array35) : (support A).card = supportSize A := by
  classical
  rw [Finset.card_eq_sum_ones, support, Finset.sum_filter, Fintype.sum_prod_type]
  unfold supportSize
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : A i j = 0 <;> simp [h]

private theorem eval_nonzero_support {L : Type*} [Field L] (w : L) (A : Array35)
    (h : eval35 w A ≠ 0) : 1 ≤ supportSize A := by
  by_contra hn
  have hz : supportSize A = 0 := by omega
  have hc : (support A).card = 0 := (support_card A).trans hz
  have hempty := Finset.card_eq_zero.mp hc
  have allzero (i : Fin 5) (j : Fin 7) : A i j = 0 := by
    by_contra hne
    have hm := (mem_support A i j).mpr hne
    simp [hempty] at hm
  exact h (by simp [eval35, allzero])

/-- Counting support is invariant under reflection and a nonzero sign. -/
private theorem reflected_size (A : Cube) (k : Fin 11)
    (h : ∀ i j, A (reflect 11 k) (reflect 5 i) (reflect 7 j) = 0 ↔ A k i j = 0) :
    supportSize (A (reflect 11 k)) = supportSize (A k) := by
  let e : Fin 5 ≃ Fin 5 := ⟨reflect 5, reflect 5, reflect5_inv, reflect5_inv⟩
  let d : Fin 7 ≃ Fin 7 := ⟨reflect 7, reflect 7, reflect7_inv, reflect7_inv⟩
  unfold supportSize
  calc
    (∑ i : Fin 5, ∑ j : Fin 7, if A (reflect 11 k) i j = 0 then 0 else 1) =
        ∑ i : Fin 5, ∑ j : Fin 7, if A (reflect 11 k) (reflect 5 i) j = 0 then 0 else 1 := by
      exact (e.sum_comp (fun i : Fin 5 => ∑ j : Fin 7,
        if A (reflect 11 k) i j = 0 then (0 : ℕ) else 1)).symm
    _ = ∑ i : Fin 5, ∑ j : Fin 7,
        if A (reflect 11 k) (reflect 5 i) (reflect 7 j) = 0 then 0 else 1 := by
      apply Finset.sum_congr rfl
      intro i _
      exact (d.sum_comp (fun j : Fin 7 =>
        if A (reflect 11 k) (reflect 5 i) j = 0 then (0 : ℕ) else 1)).symm
    _ = _ := by simp only [h]

/-- At least one of eleven nonempty slices with total support twenty
is a singleton. -/
private theorem exists_singleton {L : Type*} [Field L] (w : L) (A : Cube)
    (ht : (∑ k, supportSize (A k)) = 20)
    (hn : ∀ k, eval35 w (A k) ≠ 0) : ∃ k, supportSize (A k) = 1 := by
  by_contra h
  push Not at h
  have lower (k : Fin 11) : 2 ≤ supportSize (A k) := by
    have hp := eval_nonzero_support w (A k) (hn k)
    have hne := h k
    omega
  have hb : (∑ _ : Fin 11, (2 : ℕ)) ≤ ∑ k, supportSize (A k) :=
    Finset.sum_le_sum (fun k _ => lower k)
  rw [ht] at hb
  norm_num at hb

private theorem eval_at_origin {L : Type*} [Field L] (w : L) (A : Array35)
    (hz : ∀ i j, (i,j) ≠ (0,0) → A i j = 0) : eval35 w A = (A 0 0 : L) := by
  unfold eval35
  rw [Finset.sum_eq_single (0 : Fin 7)]
  · rw [Finset.sum_eq_single (0 : Fin 5)]
    · simp
    · intro i _ hi
      rw [hz i 0 (fun h => hi (congrArg Prod.fst h)), Int.cast_zero, zero_mul]
    · simp
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro i _
    rw [hz i j (fun h => hj (congrArg Prod.snd h)), Int.cast_zero, zero_mul]
  · simp

private theorem eval_scale {L : Type*} [Field L] (w : L) (a : ℤ) (A : Array35) :
    eval35 w (fun i j => a * A i j) = (a : L) * eval35 w A := by
  simp only [eval35, Int.cast_mul, mul_assoc, Finset.mul_sum]

/-- An equal-value singleton and its reflected partner must coincide:
otherwise the 35-kernel would contain a nonzero relation of support ≤2.
The only fixed point of inversion in the 5×7 grid is the origin. -/
theorem singleton_forces_symmetry {L : Type*} [Field L] [CharZero L]
    {w : L} (hw : IsPrimitiveRoot w 35) (A : Cube) (ε : ℤ)
    (hε : ε = 1 ∨ ε = -1)
    (href : ∀ k i j, A (reflect 11 k) (reflect 5 i) (reflect 7 j) = ε * A k i j)
    (he : ∀ k l, eval35 w (A k) = eval35 w (A l))
    (k : Fin 11) (hk : supportSize (A k) = 1)
    (hb : ∀ i j, -1 ≤ A k i j ∧ A k i j ≤ 1) :
    ε = 1 ∧ (A k 0 0 = 1 ∨ A k 0 0 = -1) ∧ eval35 w (A k) = (A k 0 0 : L) := by
  have hε0 : ε ≠ 0 := by rcases hε with h|h <;> rw [h] <;> decide
  have hsize := reflected_size A k (fun i j => by rw [href]; simp [hε0])
  have hsame : A (reflect 11 k) = A k := by
    rcases equal_eval_35_singleton hw (A (reflect 11 k)) (A k) (he _ _) hk with h|h
    · exact h
    · omega
  have hcard : (support (A k)).card = 1 := (support_card (A k)).trans hk
  obtain ⟨⟨i,j⟩, hsingle⟩ := Finset.card_eq_one.mp hcard
  have honly (u : Fin 5) (v : Fin 7) : A k u v ≠ 0 ↔ (u,v) = (i,j) := by
    rw [← mem_support, hsingle, Finset.mem_singleton]
  have hpoint : A k i j ≠ 0 := (honly i j).mpr rfl
  have hmirror : A k (reflect 5 i) (reflect 7 j) ≠ 0 := by
    rw [← hsame, href]
    exact mul_ne_zero hε0 hpoint
  have hfixed := (honly (reflect 5 i) (reflect 7 j)).mp hmirror
  have hi := reflect5_fixed i (congrArg Prod.fst hfixed)
  have hj := reflect7_fixed j (congrArg Prod.snd hfixed)
  subst i
  subst j
  have hsign : ε = 1 := by
    have hh := href k 0 0
    rw [hsame] at hh
    have hzero5 : reflect 5 0 = 0 := by decide
    have hzero7 : reflect 7 0 = 0 := by decide
    rw [hzero5, hzero7] at hh
    rcases hε with h|h
    · exact h
    · rw [h] at hh
      omega
  have ha := hb 0 0
  refine ⟨hsign, by omega, eval_at_origin w (A k) ?_⟩
  intro u v hne
  by_contra h
  exact hne ((honly u v).mp h)

/-- The central slice has even support under ordinary reflection, because
its sole possible fixed point is absent. -/
private theorem central_even (A : Array35) (h0 : A 0 0 = 0)
    (hs : ∀ i j, A (reflect 5 i) (reflect 7 j) = A i j) : supportSize A % 2 = 0 := by
  let τ (t : Fin 5 × Fin 7) := (reflect 5 t.1, reflect 7 t.2)
  have hi : Function.Involutive τ := by
    intro t
    apply Prod.ext
    · exact reflect5_inv t.1
    · exact reflect7_inv t.2
  have hc : ∀ t ∈ support A, τ t ∈ support A := by
    rintro ⟨i,j⟩ ht
    apply (mem_support A _ _).mpr
    change A (reflect 5 i) (reflect 7 j) ≠ 0
    rw [hs]
    exact (mem_support A i j).mp ht
  have hf : ∀ t ∈ support A, τ t ≠ t := by
    rintro ⟨i,j⟩ ht he
    have hi' := reflect5_fixed i (congrArg Prod.fst he)
    have hj' := reflect7_fixed j (congrArg Prod.snd he)
    subst i
    subst j
    exact (mem_support A 0 0).mp ht h0
  simpa only [support_card] using paired_card_even τ hi (support A) hc hf

/-- Signed, equal and nonzero slices of total support twenty cannot vary
modulo seven. The value ±1 and ordinary reflection are now derived,
not assumed. -/
theorem signed_slices_excluded {L : Type*} [Field L] [CharZero L]
    {w : L} (hw : IsPrimitiveRoot w 35) (A : Cube) (ε : ℤ)
    (hε : ε = 1 ∨ ε = -1)
    (href : ∀ k i j, A (reflect 11 k) (reflect 5 i) (reflect 7 j) = ε * A k i j)
    (he : ∀ k l, eval35 w (A k) = eval35 w (A l))
    (hn : ∀ k, eval35 w (A k) ≠ 0)
    (ht : (∑ k, supportSize (A k)) = 20)
    (h0 : A 0 0 0 = 0)
    (hb : ∀ k i j, -1 ≤ A k i j ∧ A k i j ≤ 1)
    (hreduced : ∃ k i j, A k i j ≠ 0 ∧
      ∃ l a b, A l a b ≠ 0 ∧ exponent385 k i j % 7 ≠ exponent385 l a b % 7) : False := by
  obtain ⟨k,hk⟩ := exists_singleton w A ht hn
  obtain ⟨hsgn,ha,hev⟩ := singleton_forces_symmetry hw A ε hε href he k hk (hb k)
  let a : ℤ := A k 0 0
  have ha' : a = 1 ∨ a = -1 := ha
  have ha0 : a ≠ 0 := by rcases ha' with h|h <;> rw [h] <;> decide
  have haa : a*a = 1 := by rcases ha' with h|h <;> rw [h] <;> norm_num
  let B : Cube := fun l i j => a * A l i j
  have hz (l i j) : B l i j = 0 ↔ A l i j = 0 := by
    change a * A l i j = 0 ↔ _
    simp [ha0]
  have hsize (l) : supportSize (B l) = supportSize (A l) := by
    simp only [supportSize, hz]
  have hs (l i j) : B (reflect 11 l) (reflect 5 i) (reflect 7 j) = B l i j := by
    simp [B, href, hsgn]
  have hbval (l) : eval35 w (B l) = 1 := by
    change eval35 w (fun i j => a * A l i j) = 1
    rw [eval_scale, he l k, hev]
    change (a : L) * (a : L) = 1
    simpa only [Int.cast_mul, Int.cast_one] using congrArg (fun x : ℤ => (x : L)) haa
  have hbt : (∑ l, supportSize (B l)) = 20 := by simpa only [hsize] using ht
  have hb0 : B 0 0 0 = 0 := (hz 0 0 0).mpr h0
  have hunit (l i j) : -1 ≤ B l i j ∧ B l i j ≤ 1 := by
    have h := hb l i j
    rcases ha' with h1|h1
    · simpa [B,h1] using h
    · simp [B,h1]; omega
  have r0 (i j) : B 0 (reflect 5 i) (reflect 7 j) = B 0 i j := by
    simpa only [show reflect 11 (0 : Fin 11) = 0 by decide] using hs 0 i j
  have hp := central_even (B 0) hb0 r0
  have r1 : B 0 4 0 = B 0 1 0 := by
    simpa only [show reflect 5 (1 : Fin 5) = 4 by decide,
      show reflect 7 (0 : Fin 7) = 0 by decide] using r0 1 0
  have r2 : B 0 3 0 = B 0 2 0 := by
    simpa only [show reflect 5 (2 : Fin 5) = 3 by decide,
      show reflect 7 (0 : Fin 7) = 0 by decide] using r0 2 0
  have c1 : B 0 0 6 = B 0 0 1 := by
    simpa only [show reflect 5 (0 : Fin 5) = 0 by decide,
      show reflect 7 (1 : Fin 7) = 6 by decide] using r0 0 1
  have c2 : B 0 0 5 = B 0 0 2 := by
    simpa only [show reflect 5 (0 : Fin 5) = 0 by decide,
      show reflect 7 (2 : Fin 7) = 5 by decide] using r0 0 2
  have c3 : B 0 0 4 = B 0 0 3 := by
    simpa only [show reflect 5 (0 : Fin 5) = 0 by decide,
      show reflect 7 (3 : Fin 7) = 4 by decide] using r0 0 3
  have pair (l) := reflected_size B l (fun i j => by rw [hs])
  have p1 : supportSize (B 10) = supportSize (B 1) := by
    simpa only [show reflect 11 (1 : Fin 11) = 10 by decide] using pair 1
  have p2 : supportSize (B 9) = supportSize (B 2) := by
    simpa only [show reflect 11 (2 : Fin 11) = 9 by decide] using pair 2
  have p3 : supportSize (B 8) = supportSize (B 3) := by
    simpa only [show reflect 11 (3 : Fin 11) = 8 by decide] using pair 3
  have p4 : supportSize (B 7) = supportSize (B 4) := by
    simpa only [show reflect 11 (4 : Fin 11) = 7 by decide] using pair 4
  have p5 : supportSize (B 6) = supportSize (B 5) := by
    simpa only [show reflect 11 (5 : Fin 11) = 6 by decide] using pair 5
  apply normalized385_not_reduced hw B hbval hbt hp hb0 (hunit 0) r1 r2 c1 c2 c3 p1 p2 p3 p4 p5
  obtain ⟨l,i,j,hn1,m,u,v,hn2,hd⟩ := hreduced
  exact ⟨l,i,j,fun h => hn1 ((hz l i j).mp h),m,u,v,fun h => hn2 ((hz m u v).mp h),hd⟩

/-- A zero evaluation at a primitive 385-th root forces the eleven
35-slices to have a common value, via relative cyclotomic irreducibility. -/
theorem common_values {L : Type*} [Field L] [CharZero L] {z : L}
    (hz : IsPrimitiveRoot z 385) (A : Cube)
    (hzero : (∑ k, eval35 (z^11) (A k) * (z^35)^k.val) = 0) :
    ∀ k l, eval35 (z^11) (A k) = eval35 (z^11) (A l) := by
  let K := IntermediateField.adjoin ℚ ({z^11} : Set L)
  have hx : IsPrimitiveRoot (z^11) 35 := IsPrimitiveRoot.pow (by decide : 0 < 385) hz (by decide : 385 = 11*35)
  have hy : IsPrimitiveRoot (z^35) 11 := IsPrimitiveRoot.pow (by decide : 0 < 385) hz (by decide : 385 = 35*11)
  let := hx.intermediateField_adjoin_isCyclotomicExtension ℚ
  let u : K := ⟨z^11, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩
  let c (k : Fin 11) : K := eval35 u (A k)
  have hc (k : Fin 11) : algebraMap K L (c k) = eval35 (z^11) (A k) := by
    simp [c,u,eval35]
  have hsum : (∑ k, algebraMap K L (c k) * (z^35)^k.val) = 0 := by
    simpa only [hc] using hzero
  have h := (PathUAM.RelativeCyclotomic.prime_slices 35 11 (by decide) (by decide) K L hy c).mp hsum
  intro k l
  rw [← hc k, ← hc l, h k l]

/-- A minimal signed zero relation in 385-coordinates, with saturated
support and no origin, cannot have variation in every prime coordinate.
The nonzero common slice value follows from minimality rather than being
an extra hypothesis. The explicit weight and centering conditions are
still supplied by the caller. -/
theorem exclude_minimal_signed385 {L : Type*} [Field L] [CharZero L] {z : L}
    (hz : IsPrimitiveRoot z 385) (A : Cube) (ε : ℤ)
    (hε : ε = 1 ∨ ε = -1)
    (href : ∀ k i j, A (reflect 11 k) (reflect 5 i) (reflect 7 j) = ε * A k i j)
    (ht : (∑ k, supportSize (A k)) = 20)
    (h0 : A 0 0 0 = 0)
    (hb : ∀ k i j, -1 ≤ A k i j ∧ A k i j ≤ 1)
    (s : Finset (Fin 11 × Fin 5 × Fin 7))
    (hout : ∀ t ∉ s, A t.1 t.2.1 t.2.2 = 0)
    (hm : PathUAM.Localization.MinimalZero (fun t : Fin 11 × Fin 5 × Fin 7 =>
      (A t.1 t.2.1 t.2.2 : L) * (z^11)^(7*t.2.1.val+5*t.2.2.val) * (z^35)^t.1.val) s)
    (hvary : ∃ a ∈ s, ∃ b ∈ s, a.1 ≠ b.1)
    (hreduced : ∃ k i j, A k i j ≠ 0 ∧
      ∃ l a b, A l a b ≠ 0 ∧ exponent385 k i j % 7 ≠ exponent385 l a b % 7) : False := by
  classical
  -- Keep the product type explicit: sum_prod_type must see its structure.
  let f (t : Fin 11 × Fin 5 × Fin 7) :=
    (A t.1 t.2.1 t.2.2 : L) * (z^11)^(7*t.2.1.val+5*t.2.2.val) * (z^35)^t.1.val
  let V (k : Fin 11) := eval35 (z^11) (A k)
  let W (k : Fin 11) := (z^35)^k.val
  have outside (t : Fin 11 × Fin 5 × Fin 7) (h : t ∉ s) : f t = 0 := by
    simp [f, hout t h]
  have hsum : ∑ t : Fin 11 × Fin 5 × Fin 7, f t = 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ s) (fun t _ h => outside t h)]
    exact hm.2.1
  -- eval35 sums columns first, whereas the product type sums rows first.
  -- Prove the change of order once and reuse it for the whole sum and fibers.
  have hslice (k : Fin 11) :
      (∑ i : Fin 5, ∑ j : Fin 7, f (k,i,j)) = V k * W k := by
    simp only [f, V, W, eval35, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hfull : (∑ k, V k * W k) = 0 := by
    simpa only [Fintype.sum_prod_type, hslice] using hsum
  have he := common_values hz A hfull
  -- The indicator of a fiber depends only on its first coordinate.
  have hfiber (k : Fin 11) :
      (∑ t : Fin 11 × Fin 5 × Fin 7, if t.1 = k then f t else 0) = V k * W k := by
    simp only [Fintype.sum_prod_type]
    calc
      (∑ l : Fin 11, ∑ i : Fin 5, ∑ j : Fin 7,
          if l = k then f (l,i,j) else 0) =
          ∑ l : Fin 11, if l = k then V l * W l else 0 := by
        apply Finset.sum_congr rfl
        intro l _
        by_cases hl : l = k
        · simp only [if_pos hl]
          exact hslice l
        · simp only [if_neg hl, Finset.sum_const_zero]
      _ = V k * W k := by simp
  have hn (k : Fin 11) : V k ≠ 0 :=
    PathUAM.ThreePrimeSupport.common_fiber_nonzero s f Prod.fst hm outside hvary V W hfiber he k
  have h35 : IsPrimitiveRoot (z^11) 35 := IsPrimitiveRoot.pow (by decide : 0 < 385) hz (by decide : 385 = 11*35)
  exact signed_slices_excluded h35 A ε hε href he hn ht h0 hb hreduced

#print axioms singleton_forces_symmetry
#print axioms signed_slices_excluded
#print axioms common_values
#print axioms exclude_minimal_signed385
end PathUAM.Conductor385Closure
