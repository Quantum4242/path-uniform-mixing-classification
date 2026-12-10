import PathUAM.PathZNormalized385
import PathUAM.PathZZRelationTransport
import PathUAM.PathResidueCoordinates

/-! DP I §3.5: eliminate a reduced 385-conductor in actual cyclic
coordinates. The slice lemma is reused, not reproved. Only the transport
from a centered block of the full spectral relation remains upstream. -/
namespace PathUAM.Cyclic385
open scoped BigOperators
open PathUAM.ConductorBridge PathUAM.Conductor385Closure
open PathUAM.SupportGap PathUAM.Localization

abbrev T := Fin 11 × Fin 5 × Fin 7

def index (t : T) : Fin 385 :=
  ⟨exponent385 t.1 t.2.1 t.2.2, Nat.mod_lt _ (by decide)⟩

theorem index_bijective : Function.Bijective index := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by simp⟩
  intro a b he
  have h := congrArg Fin.val he
  change (35*a.1.val+77*a.2.1.val+55*a.2.2.val)%385 =
    (35*b.1.val+77*b.2.1.val+55*b.2.2.val)%385 at h
  have h11 := congrArg (fun n : ℕ => n % 11) h
  have h5 := congrArg (fun n : ℕ => n % 5) h
  have h7 := congrArg (fun n : ℕ => n % 7) h
  change ((35*a.1.val+77*a.2.1.val+55*a.2.2.val)%385)%11 =
    ((35*b.1.val+77*b.2.1.val+55*b.2.2.val)%385)%11 at h11
  change ((35*a.1.val+77*a.2.1.val+55*a.2.2.val)%385)%5 =
    ((35*b.1.val+77*b.2.1.val+55*b.2.2.val)%385)%5 at h5
  change ((35*a.1.val+77*a.2.1.val+55*a.2.2.val)%385)%7 =
    ((35*b.1.val+77*b.2.1.val+55*b.2.2.val)%385)%7 at h7
  rw [Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 385),
    Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 385)] at h11
  rw [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 385),
    Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 385)] at h5
  rw [Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 385),
    Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 385)] at h7
  have hk : 35*a.1.val ≡ 35*b.1.val [MOD 11] := by
    change (35*a.1.val)%11 = (35*b.1.val)%11
    omega
  have hi : 77*a.2.1.val ≡ 77*b.2.1.val [MOD 5] := by
    change (77*a.2.1.val)%5 = (77*b.2.1.val)%5
    omega
  have hj : 55*a.2.2.val ≡ 55*b.2.2.val [MOD 7] := by
    change (55*a.2.2.val)%7 = (55*b.2.2.val)%7
    omega
  apply Prod.ext
  · apply Fin.ext
    exact (Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 11 35) hk).eq_of_lt_of_lt a.1.isLt b.1.isLt
  · apply Prod.ext
    · apply Fin.ext
      exact (Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 5 77) hi).eq_of_lt_of_lt a.2.1.isLt b.2.1.isLt
    · apply Fin.ext
      exact (Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 7 55) hj).eq_of_lt_of_lt a.2.2.isLt b.2.2.isLt

noncomputable def equiv : T ≃ Fin 385 := Equiv.ofBijective index index_bijective

theorem equiv_reflect (k : Fin 11) (i : Fin 5) (j : Fin 7) :
    equiv (reflect 11 k, reflect 5 i, reflect 7 j) = reflect 385 (equiv (k,i,j)) := by
  apply Fin.ext
  change (35*((11-k.val)%11)+77*((5-i.val)%5)+55*((7-j.val)%7))%385 =
    (385-(35*k.val+77*i.val+55*j.val)%385)%385
  have hk := k.isLt
  have hi := i.isLt
  have hj := j.isLt
  omega

theorem reflect_involutive : Function.Involutive (reflect 385) := by
  intro i
  apply Fin.ext
  change (385-(385-i.val)%385)%385 = i.val
  have hi := i.isLt
  omega

theorem reflect_fixed (i : Fin 385) (h : reflect 385 i = i) : i = 0 := by
  apply Fin.ext
  have he := congrArg Fin.val h
  change (385-i.val)%385 = i.val at he
  have hi := i.isLt
  change i.val = 0
  omega

private theorem term_eq {L : Type*} [Field L] {z : L}
    (hz : IsPrimitiveRoot z 385) (c : Fin 385 → ℤ) (t : T) :
    (c (equiv t) : L) * (z^11)^(7*t.2.1.val+5*t.2.2.val) * (z^35)^t.1.val =
      (c (equiv t) : L) * z^(equiv t).val := by
  have he : z^(35*t.1.val+77*t.2.1.val+55*t.2.2.val) = z^(equiv t).val := by
    change z^_ = z^((35*t.1.val+77*t.2.1.val+55*t.2.2.val)%385)
    rw [hz.eq_orderOf, pow_mod_orderOf]
  rw [← he]
  calc
    _ = (c (equiv t) : L) * (z^(11*(7*t.2.1.val+5*t.2.2.val)) * z^(35*t.1.val)) := by
      rw [pow_mul z 11, pow_mul z 35, mul_assoc]
    _ = (c (equiv t) : L) * z^(35*t.1.val+77*t.2.1.val+55*t.2.2.val) := by
      rw [← pow_add, show 11*(7*t.2.1.val+5*t.2.2.val)+35*t.1.val =
        35*t.1.val+77*t.2.1.val+55*t.2.2.val by omega]

/-- The exact nonzero support count is preserved by the CRT permutation. -/
theorem support_transport (c : Fin 385 → ℤ) :
    (∑ k : Fin 11, supportSize (fun i : Fin 5 => fun j : Fin 7 => c (equiv (k,i,j)))) =
      (Finset.univ.filter (fun t : Fin 385 => c t ≠ 0)).card := by
  classical
  let f (t : Fin 385) : ℕ := if c t = 0 then 0 else 1
  calc
    _ = ∑ t : T, f (equiv t) := by
      simp only [supportSize, Fintype.sum_prod_type, f]
    _ = ∑ t : Fin 385, f t := equiv.sum_comp f
    _ = _ := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : c t = 0 <;> simp [f,h]

/-- A centered, reflection-signed, reduced minimal 385 relation with
root-weight at most twenty is impossible. The hypotheses now concern the
cyclic coefficient vector, not an assumed eleven-slice decomposition. -/
theorem exclude_cyclic {L : Type*} [Field L] [CharZero L] {z : L}
    (hz : IsPrimitiveRoot z 385) (c : Fin 385 → ℤ) (ε : ℤ)
    (hε : ε = 1 ∨ ε = -1) (h0 : c 0 = 0)
    (href : ∀ i, c (reflect 385 i) = ε * c i)
    (s : Finset (Fin 385)) (hs : ∀ i, i ∈ s ↔ c i ≠ 0)
    (hm : MinimalZero (fun t => (c t : L) * z^t.val) s)
    (hw : (∑ t ∈ s, (c t).natAbs) ≤ 20)
    (h5 : ∃ a ∈ s, ∃ b ∈ s, a.val % 5 ≠ b.val % 5)
    (h7 : ∃ a ∈ s, ∃ b ∈ s, a.val % 7 ≠ b.val % 7)
    (h11 : ∃ a ∈ s, ∃ b ∈ s, a.val % 11 ≠ b.val % 11) : False := by
  classical
  have hout (i : Fin 385) (hi : i ∉ s) : c i = 0 := by
    by_contra h
    exact hi ((hs i).2 h)
  have hε0 : ε ≠ 0 := by rcases hε with h|h <;> rw [h] <;> decide
  have heven := paired_card_even (reflect 385) reflect_involutive s (by
    intro i hi
    apply (hs _).2
    rw [href]
    exact mul_ne_zero hε0 ((hs i).1 hi)) (by
    intro i hi he
    have he0 := reflect_fixed i he
    exact (hs i).1 hi (by rw [he0,h0]))
  have hbig : 5+7+11 ≤ s.card+4 :=
    PathUAM.CyclicBudget.triple_cyclic 5 7 11 (by decide) (by decide) (by decide)
      (by decide) (by decide) hz c s hout hm h5 h7 h11
  obtain ⟨hc,hu⟩ := budget20_unit s (fun i => (c i).natAbs) (by
    intro i hi
    have hn := (hs i).1 hi
    omega) hw (by omega) heven
  let A : Cube := fun k i j => c (equiv (k,i,j))
  let S : Finset T := s.image equiv.symm
  have hmem (t : T) : t ∈ S ↔ equiv t ∈ s := by
    constructor
    · intro ht
      obtain ⟨a,ha,he⟩ := Finset.mem_image.mp ht
      have he' : a = equiv t := by
        rw [← he,Equiv.apply_symm_apply]
      simpa only [he'] using ha
    · intro ht
      exact Finset.mem_image.mpr ⟨equiv t,ht,equiv.symm_apply_apply t⟩
  have hA0 : A 0 0 0 = 0 := by
    have hE : equiv (0,0,0) = (0 : Fin 385) := by
      apply Fin.ext
      rfl
    simp only [A,hE,h0]
  have hAr (k : Fin 11) (i : Fin 5) (j : Fin 7) :
      A (reflect 11 k) (reflect 5 i) (reflect 7 j) = ε * A k i j := by
    simp only [A,equiv_reflect,href]
  have hAt : (∑ k, supportSize (A k)) = 20 := by
    have hsf : Finset.univ.filter (fun t : Fin 385 => c t ≠ 0) = s := by
      ext t
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using (hs t).symm
    change (∑ k : Fin 11, supportSize (fun i : Fin 5 => fun j : Fin 7 => c (equiv (k,i,j)))) = 20
    rw [support_transport,hsf,hc]
  have hAb (k : Fin 11) (i : Fin 5) (j : Fin 7) : -1 ≤ A k i j ∧ A k i j ≤ 1 := by
    change -1 ≤ c (equiv (k,i,j)) ∧ c (equiv (k,i,j)) ≤ 1
    by_cases hh : equiv (k,i,j) ∈ s
    · have hu' := hu _ hh
      omega
    · rw [hout _ hh]
      decide
  have hAo (t : T) (ht : t ∉ S) : A t.1 t.2.1 t.2.2 = 0 := by
    exact hout (equiv t) (fun h => ht ((hmem t).2 h))
  let F (t : T) : L := (A t.1 t.2.1 t.2.2 : L) *
    (z^11)^(7*t.2.1.val+5*t.2.2.val) * (z^35)^t.1.val
  have hF (t : T) : F t = (c (equiv t) : L) * z^(equiv t).val := term_eq hz c t
  have hAm : MinimalZero F S := by
    apply PathUAM.RelationTransport.minimal_image s equiv.symm
      (fun t => (c t : L) * z^t.val) F
    · intro a _ b _ hab
      exact equiv.symm.injective hab
    · intro a _
      rw [hF, Equiv.apply_symm_apply]
    · exact hm
  have hV11 : ∃ a ∈ S, ∃ b ∈ S, a.1 ≠ b.1 := by
    obtain ⟨a,ha,b,hb,h⟩ := h11
    refine ⟨equiv.symm a,(hmem _).2 (by simpa using ha),equiv.symm b,(hmem _).2 (by simpa using hb),?_⟩
    intro he
    let u := equiv.symm a
    let v := equiv.symm b
    have he' : u.1 = v.1 := he
    have hmod (t : T) : (equiv t).val % 11 = (35*t.1.val)%11 := by
      change ((35*t.1.val+77*t.2.1.val+55*t.2.2.val)%385)%11 = _
      omega
    have hh : (equiv u).val % 11 = (equiv v).val % 11 := by
      calc
        _ = (35*u.1.val)%11 := hmod u
        _ = (35*v.1.val)%11 := by rw [he']
        _ = _ := (hmod v).symm
    exact h (by simpa only [u,v,Equiv.apply_symm_apply] using hh)
  have hV7 : ∃ k i j, A k i j ≠ 0 ∧
      ∃ l a b, A l a b ≠ 0 ∧ exponent385 k i j % 7 ≠ exponent385 l a b % 7 := by
    obtain ⟨a,ha,b,hb,h⟩ := h7
    let u := equiv.symm a
    let v := equiv.symm b
    refine ⟨u.1,u.2.1,u.2.2,?_,v.1,v.2.1,v.2.2,?_,?_⟩
    · change c (equiv u) ≠ 0
      simpa only [u,Equiv.apply_symm_apply] using (hs a).1 ha
    · change c (equiv v) ≠ 0
      simpa only [v,Equiv.apply_symm_apply] using (hs b).1 hb
    · change (equiv u).val % 7 ≠ (equiv v).val % 7
      simpa only [u,v,Equiv.apply_symm_apply] using h
  exact exclude_minimal_signed385 hz A ε hε hAr hAt hA0 hAb S hAo hAm hV11 hV7

/-- A normalized minimal block of reduced order 385 cannot occur in
any odd cyclic relation of weight at most twenty, with zero origin and
signed reflection. The block need not be assumed reflection-invariant:
its support first exhausts the full relation by the 19-point bound. -/
theorem exclude_block {L : Type*} [Field L] [CharZero L]
    (n : ℕ) [NeZero n] (hnodd : n % 2 = 1) {w : L}
    (hw : IsPrimitiveRoot w n) (c : Fin n → ℤ) (ε : ℤ)
    (hε : ε = 1 ∨ ε = -1) (h0 : c 0 = 0)
    (href : ∀ i, c (reflect n i) = ε * c i)
    (s t : Finset (Fin n)) (hs : ∀ i, i ∈ s ↔ c i ≠ 0)
    (ht : t ⊆ s) (hz : (∑ i ∈ s, (c i : L) * w^i.val) = 0)
    (hweight : (∑ i ∈ s, (c i).natAbs) ≤ 20)
    (hm : MinimalZero (fun i => (c i : L) * w^i.val) t)
    (g r : ℕ) (E : Fin n → ℕ) (hng : n = g*385) (hr : r < g)
    (hE : ∀ i ∈ t, i.val = r+g*E i)
    (hbound : ∀ i ∈ t, E i < 385)
    (hinj : ∀ i ∈ t, ∀ j ∈ t, E i = E j → i = j)
    (hroot : IsPrimitiveRoot (w^g) 385)
    (hnorm : MinimalZero (fun i => (c i : L) * (w^g)^E i) t)
    (hred : ∀ p : ℕ, p.Prime → p ∣ 385 →
      ∃ i ∈ t, ∃ j ∈ t, E i % p ≠ E j % p) : False := by
  classical
  have hpos (i : Fin n) (hi : i ∈ s) : 1 ≤ (c i).natAbs := by
    have hne := (hs i).1 hi
    omega
  have hsize : s.card ≤ 20 := by
    have hle : s.card ≤ ∑ i ∈ s, (c i).natAbs := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum hpos
    omega
  have hbig : 5+7+11 ≤ t.card+4 :=
    PathUAM.RelationTransport.indexed_triple_bound 5 7 11 (by decide) (by decide)
      (by decide) (by decide) (by decide) hroot t c E hbound hinj hnorm
      (hred 5 (by decide) (by decide)) (hred 7 (by decide) (by decide))
      (hred 11 (by decide) (by decide))
  have hterm (i : Fin n) (hi : i ∈ s) : (c i : L) * w^i.val ≠ 0 :=
    mul_ne_zero (by simpa using (hs i).1 hi) (pow_ne_zero _ (hw.ne_zero (NeZero.ne n)))
  have hex : t = s := large_block_exhausts (fun i : Fin n => (c i : L) * w^i.val)
    s t ht hz hm.2.1 hterm hsize (by omega)
  subst t
  have hε0 : ε ≠ 0 := by rcases hε with h|h <;> rw [h] <;> decide
  have hg : 0 < g := by omega
  have hclose (i : Fin n) (hi : i ∈ s) : reflect n i ∈ s := by
    apply (hs _).2
    rw [href]
    exact mul_ne_zero hε0 ((hs i).1 hi)
  have hnot0 (i : Fin n) (hi : i ∈ s) : 0 < i.val := by
    by_contra hn
    have he : i = 0 := by
      apply Fin.ext
      change i.val = 0
      exact Nat.eq_zero_of_not_pos hn
    exact (hs i).1 hi (by rw [he,h0])
  have hrefl (i : Fin n) (hi : i ∈ s) : i.val + (reflect n i).val = n := by
    have hlt := i.isLt
    have hip := hnot0 i hi
    change i.val+(n-i.val)%n = n
    rw [Nat.mod_eq_of_lt (show n-i.val < n by omega)]
    omega
  have hr0 : r = 0 := PathUAM.ReducedConductor.odd_coset_center n g 385 r hnodd hng hr
    s hm.1 (fun i => i.val) E hE (by
      intro i hi
      exact ⟨reflect n i,hclose i hi,Or.inr (hrefl i hi)⟩)
  have hscale (i : Fin n) (hi : i ∈ s) : i.val = g*E i := by
    simpa only [hr0,zero_add] using hE i hi
  let C (j : Fin 385) : Fin n := ⟨g*j.val, by
    rw [hng]
    exact Nat.mul_lt_mul_of_pos_left j.isLt hg⟩
  let P (i : Fin n) : Fin 385 := ⟨E i % 385,Nat.mod_lt _ (by decide)⟩
  have hp (i : Fin n) (hi : i ∈ s) : (P i).val = E i := Nat.mod_eq_of_lt (hbound i hi)
  have hCP (i : Fin n) (hi : i ∈ s) : C (P i) = i := by
    apply Fin.ext
    change g*(P i).val = i.val
    rw [hp i hi,hscale i hi]
  have hCi : Function.Injective C := by
    intro a b he
    apply Fin.ext
    have he' : g*a.val = g*b.val := congrArg Fin.val he
    exact mul_left_cancel₀ (Nat.ne_of_gt hg) he'
  have hCr (j : Fin 385) : C (reflect 385 j) = reflect n (C j) := by
    apply Fin.ext
    change g*((385-j.val)%385) = (n-g*j.val)%n
    by_cases hj : j.val = 0
    · simp [hj]
    · have hjlt := j.isLt
      have hlt : g*j.val < n := (C j).isLt
      have hgp : 0 < g*j.val := Nat.mul_pos hg (by omega)
      rw [Nat.mod_eq_of_lt (show 385-j.val < 385 by omega),
        Nat.mod_eq_of_lt (show n-g*j.val < n by omega),hng,Nat.mul_sub]
  let b (j : Fin 385) : ℤ := c (C j)
  let S : Finset (Fin 385) := s.image P
  have hS (j : Fin 385) : j ∈ S ↔ C j ∈ s := by
    constructor
    · intro hj
      obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hj
      rw [← he,hCP i hi]
      exact hi
    · intro hj
      exact Finset.mem_image.mpr ⟨C j,hj,hCi (hCP (C j) hj)⟩
  have hS' (j : Fin 385) : j ∈ S ↔ b j ≠ 0 := (hS j).trans (hs (C j))
  have hP (i : Fin n) (hi : i ∈ s) (j : Fin n) (hj : j ∈ s) (he : P i = P j) : i = j := by
    rw [← hCP i hi,← hCP j hj,he]
  have hb0 : b 0 = 0 := by
    have he : C 0 = (0 : Fin n) := by
      apply Fin.ext
      change g*0 = 0
      simp
    change c (C 0) = 0
    rw [he,h0]
  have hbr (j : Fin 385) : b (reflect 385 j) = ε * b j := by
    change c (C (reflect 385 j)) = ε*c (C j)
    rw [hCr,href]
  have hbp (i : Fin n) (hi : i ∈ s) : b (P i) = c i := by
    change c (C (P i)) = c i
    rw [hCP i hi]
  have hbweight : (∑ j ∈ S, (b j).natAbs) ≤ 20 := by
    change (∑ j ∈ s.image P, (b j).natAbs) ≤ 20
    rw [Finset.sum_image hP]
    calc
      _ = ∑ i ∈ s, (c i).natAbs := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hbp i hi]
      _ ≤ 20 := hweight
  have hbm : MinimalZero (fun j : Fin 385 => (b j : L) * (w^g)^j.val) S := by
    apply PathUAM.RelationTransport.minimal_image s P (fun i => (c i : L) * (w^g)^E i)
      (fun j : Fin 385 => (b j : L) * (w^g)^j.val) hP
    · intro i hi
      rw [hbp i hi,hp i hi]
    · exact hnorm
  have hv (p : ℕ) (h : ∃ i ∈ s, ∃ j ∈ s, E i % p ≠ E j % p) :
      ∃ a ∈ S, ∃ b ∈ S, a.val % p ≠ b.val % p := by
    obtain ⟨i,hi,j,hj,hne⟩ := h
    exact ⟨P i,Finset.mem_image.mpr ⟨i,hi,rfl⟩,P j,Finset.mem_image.mpr ⟨j,hj,rfl⟩,
      by simpa only [hp i hi,hp j hj] using hne⟩
  exact exclude_cyclic hroot b ε hε hb0 hbr S hS' hbm hbweight
    (hv 5 (hred 5 (by decide) (by decide))) (hv 7 (hred 7 (by decide) (by decide)))
    (hv 11 (hred 11 (by decide) (by decide)))

#print axioms index_bijective
#print axioms equiv_reflect
#print axioms reflect_involutive
#print axioms reflect_fixed
#print axioms support_transport
#print axioms exclude_cyclic
#print axioms exclude_block
end PathUAM.Cyclic385
