import PathUAM.PathZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZNoncentral35Transport

/-! DP I §3.4: count the actual ambient Type IV relations, not just
possible 5×7 shapes. A noncentral orbit, one row, and one column determine
an entire spectral coefficient vector. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.Noncentral35Count
open OddCyclicLift ComponentDecomposition CosetArrayTransport Noncentral35Transport

/-- A single reflection component is determined by its values on one
of its two cosets. -/
theorem single_coset_ext (m g r : ℕ) (hn : 2*m+1=g*35)
    (hr : 0<r) (hR : 2*r<g) (c d : Fin m → ℤ)
    (hc : component m g r c=c) (hd : component m g r d=d)
    (he : ∀ j : Fin (2*m+1), j.val%g=r → lift m c j=lift m d j) : c=d := by
  funext i
  have hp (v : Fin m → ℤ) (hv : component m g r v=v) :
      (if (i.val+1)%g=r then v i else 0)+
      (if (2*m+1-(i.val+1))%g=r then v i else 0)=v i := by
    rw [select_pair (2*m+1) g 35 (i.val+1) (2*m+1-(i.val+1)) r
      (by omega) hn (by have := i.isLt; omega) hr hR]
    exact congrFun hv i
  calc
    c i = _ := (hp c hc).symm
    _ = (if (i.val+1)%g=r then d i else 0)+
        (if (2*m+1-(i.val+1))%g=r then d i else 0) := by
      congr 1
      · by_cases h : (i.val+1)%g=r
        · simp only [if_pos h]
          have hh := he (idx m (i,false)) (by simpa [idx] using h)
          simpa only [lift_idx] using hh
        · simp only [if_neg h]
      · by_cases h : (2*m+1-(i.val+1))%g=r
        · simp only [if_pos h]
          have hh := he (idx m (i,true)) (by simpa [idx] using h)
          simpa only [lift_idx] using hh
        · simp only [if_neg h]
    _ = d i := hp d hd

/-- The explicit rectangle in the charge +2 orientation. -/
def rectangle (i0 : Fin 5) (j0 : Fin 7) (i : Fin 5) (j : Fin 7) : ℤ :=
  (if i=i0 then 1 else 0)-(if j=j0 then 1 else 0)

/-- The full finite rectangle has six +1 and four -1 entries. This
identity applies to arbitrary integer statistics, not just weight. -/
theorem rectangle_stat (i0 : Fin 5) (j0 : Fin 7) (F : ℤ → ℤ) (hF : F 0=0) :
    (∑ i : Fin 5, ∑ j : Fin 7, F (rectangle i0 j0 i j))=6*F 1+4*F (-1) := by
  classical
  have row (i : Fin 5) : (∑ j : Fin 7, F (rectangle i0 j0 i j)) =
      if i=i0 then 6*F 1 else F (-1) := by
    have hs := Finset.sum_erase_add (Finset.univ : Finset (Fin 7))
      (fun j => F (rectangle i0 j0 i j)) (Finset.mem_univ j0)
    rw [← hs]
    by_cases hi : i=i0
    · rw [if_pos hi]
      have he : (∑ j ∈ (Finset.univ : Finset (Fin 7)).erase j0,
          F (rectangle i0 j0 i j))=6*F 1 := by
        calc
          _ = ∑ _j ∈ (Finset.univ : Finset (Fin 7)).erase j0, F 1 := by
            apply Finset.sum_congr rfl
            intro j hj
            simp [rectangle,hi,(Finset.mem_erase.mp hj).1]
          _ = _ := by simp [Finset.card_erase_of_mem (Finset.mem_univ j0),nsmul_eq_mul]
      rw [he]
      simp [rectangle,hi,hF]
    · rw [if_neg hi]
      have he : (∑ j ∈ (Finset.univ : Finset (Fin 7)).erase j0,
          F (rectangle i0 j0 i j))=0 := by
        apply Finset.sum_eq_zero
        intro j hj
        simp [rectangle,hi,(Finset.mem_erase.mp hj).1,hF]
      rw [he]
      simp [rectangle,hi]
  simp_rw [row]
  have hs := Finset.sum_erase_add (Finset.univ : Finset (Fin 5))
    (fun i => if i=i0 then 6*F 1 else F (-1)) (Finset.mem_univ i0)
  rw [← hs]
  have he : (∑ i ∈ (Finset.univ : Finset (Fin 5)).erase i0,
      if i=i0 then 6*F 1 else F (-1))=4*F (-1) := by
    calc
      _ = ∑ _i ∈ (Finset.univ : Finset (Fin 5)).erase i0, F (-1) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [(Finset.mem_erase.mp hi).1]
      _ = _ := by simp [Finset.card_erase_of_mem (Finset.mem_univ i0),nsmul_eq_mul]
  rw [he,if_pos rfl,add_comm]

abbrev Code (g : ℕ) := Fin (g/2) × Fin 5 × Fin 7

def residue {g : ℕ} (k : Code g) : ℕ := k.1.val+1

private theorem residue_lt {g : ℕ} (k : Code g) : residue k<g := by
  have := k.1.isLt
  unfold residue
  omega

private theorem residue_range {g : ℕ} (hodd : g%2=1) (k : Code g) :
    0<residue k ∧ 2*residue k<g := by
  have := k.1.isLt
  unfold residue
  omega

/-- An encoding retains the single-orbit support condition as well as
every actual coefficient in the chosen 35-coset. -/
def Encodes (m g : ℕ) (hn : 2*m+1=g*35) (c : Fin m → ℤ) (k : Code g) : Prop :=
  component m g (residue k) c=c ∧
  ∀ i j, lift m c (embed (2*m+1) g (5*7) (residue k) hn (residue_lt k)
    (ResidueCoordinates.index 5 7 (i,j)))=rectangle k.2.1 k.2.2 i j

/-- The actual Type IV rectangle yields a valid code. -/
theorem encode_mixed (m g r : ℕ) (hn : 2*m+1=g*35) (hr : 0<r) (hR : 2*r<g)
    (c : Fin m → ℤ) (hc : component m g r c=c)
    (a : Fin 5 → ℤ) (b : Fin 7 → ℤ)
    (hA : ∀ i j, lift m c (embed (2*m+1) g (5*7) r hn (by omega)
      (ResidueCoordinates.index 5 7 (i,j)))=a i+b j)
    (ha : ∃ i k, a i≠a k) (hb : ∃ j l, b j≠b l)
    (hL : OddMoments.weight c≤10) (hQ : FreeMoments.charge c=2) :
    ∃ k : Code g, Encodes m g hn c k := by
  obtain ⟨i0,j0,he⟩ := actual_mixed m g r hn hr hR c a b hA ha hb
    (by rw [hc]; exact hL) (by rw [hc]; exact hQ)
  let k : Code g := (⟨r-1,by omega⟩,i0,j0)
  have hk : residue k=r := by
    change r-1+1=r
    omega
  refine ⟨k,?_⟩
  unfold Encodes
  refine ⟨?_,?_⟩
  · simpa only [hk] using hc
  · intro i j
    change lift m c (embed (2*m+1) g (5*7) (residue k) hn (residue_lt k)
      (ResidueCoordinates.index 5 7 (i,j)))=rectangle i0 j0 i j
    have hemb : embed (2*m+1) g (5*7) (residue k) hn (residue_lt k)
        (ResidueCoordinates.index 5 7 (i,j)) =
        embed (2*m+1) g (5*7) r hn (by omega) (ResidueCoordinates.index 5 7 (i,j)) := by
      apply Fin.ext
      change residue k+g*(ResidueCoordinates.index 5 7 (i,j)).val =
        r+g*(ResidueCoordinates.index 5 7 (i,j)).val
      rw [hk]
    rw [hemb]
    exact he i j

/-- The same code cannot describe two distinct ambient spectral vectors. -/
theorem code_unique (m g : ℕ) (hn : 2*m+1=g*35) (c d : Fin m → ℤ)
    (k : Code g) (hc : Encodes m g hn c k) (hd : Encodes m g hn d k) : c=d := by
  have hodd : g%2=1 := by omega
  obtain ⟨hr,hR⟩ := residue_range hodd k
  apply single_coset_ext m g (residue k) hn hr hR c d hc.1 hd.1
  intro j hj
  obtain ⟨l,hl⟩ := embed_surjective_on (2*m+1) g 35 (residue k) hn (residue_lt k) j hj
  obtain ⟨⟨i,t⟩,hit⟩ := (ResidueCoordinates.index_bijective 5 7 (by decide)).surjective l
  rw [← hl,← hit]
  exact (hc.2 i t).trans (hd.2 i t).symm

/-- All Type IV statistics are exact in the ambient spectral vector. -/
theorem code_statistics (m g : ℕ) (hn : 2*m+1=g*35) (c : Fin m → ℤ)
    (k : Code g) (hc : Encodes m g hn c k) (F : ℤ → ℤ) (hF : F 0=0) :
    (∑ i : Fin m, F (c i))=6*F 1+4*F (-1) := by
  have hodd : g%2=1 := by omega
  obtain ⟨hr,hR⟩ := residue_range hodd k
  calc
    _ = ∑ i : Fin m, F (component m g (residue k) c i) := by rw [hc.1]
    _ = ∑ j : Fin (2*m+1), if j.val%g=residue k then F (lift m c j) else 0 :=
      (coset_component_stat m g 35 (residue k) (by omega) hn hr hR c F hF).symm
    _ = ∑ i : Fin 5, ∑ j : Fin 7, F (rectangle k.2.1 k.2.2 i j) := by
      rw [statistic_coset m c g 5 7 (residue k) (by decide) hn (residue_lt k) F]
      simp only [hc.2]
    _ = _ := rectangle_stat k.2.1 k.2.2 F hF

/-- Cardinality of the whole encoded class, across all noncentral
reflection orbits, is at most 35 floor(g/2) ≤ m. -/
theorem countIV (m g : ℕ) (hn : 2*m+1=g*35) (S : Finset (Fin m → ℤ))
    (hS : ∀ c ∈ S, ∃ k : Code g, Encodes m g hn c k) : S.card≤m := by
  classical
  let f : (↥S) → Code g := fun c => Classical.choose (hS c.val c.property)
  have hf (c : ↥S) : Encodes m g hn c.val (f c) := Classical.choose_spec (hS c.val c.property)
  have hinj : Function.Injective f := by
    intro c d he
    apply Subtype.ext
    have hd := hf d
    rw [← he] at hd
    exact code_unique m g hn c.val d.val (f c) (hf c) hd
  have hcard := Fintype.card_le_of_injective f hinj
  have hn' : S.card≤(g/2)*5*7 := by
    simpa [Code,Fintype.card_prod,mul_assoc] using hcard
  omega

/-- Feed the actual class into the existing type-III/IV error bound. -/
theorem code_shape (m g : ℕ) (hn : 2*m+1=g*35) (c : Fin m → ℤ)
    (k : Code g) (hc : Encodes m g hn c k) : ClassCosts.ShapeIII c := by
  have hstat := code_statistics m g hn c k hc
  have hw : (OddMoments.weight c : ℤ)=∑ i, |c i| := by
    unfold OddMoments.weight
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0≤c i
    · rw [abs_of_nonneg hi]
      exact Int.natAbs_of_nonneg hi
    · have hi' : c i≤0 := by omega
      rw [abs_of_nonpos hi']
      exact Int.ofNat_natAbs_of_nonpos hi'
  have pos : ((TargetCounts.positive c).card : ℤ) = ∑ i, if 0<c i then 1 else 0 := by
    rw [TargetCounts.positive,Finset.card_eq_sum_ones,Nat.cast_sum,Finset.sum_filter]
    simp
  have dbl : ((TargetCounts.doubled c).card : ℤ) = ∑ i, if 2≤c i then 1 else 0 := by
    rw [TargetCounts.doubled,Finset.card_eq_sum_ones,Nat.cast_sum,Finset.sum_filter]
    simp
  have hW := hw.trans (hstat (fun z => |z|) (by norm_num))
  have hQ := hstat id rfl
  have hP := pos.trans (hstat (fun z => if 0<z then 1 else 0) (by norm_num))
  have hD := dbl.trans (hstat (fun z => if 2≤z then 1 else 0) (by norm_num))
  have hd0 : (TargetCounts.doubled c).card = 0 := by
    have hdz : ((TargetCounts.doubled c).card : ℤ) = 0 := hD.trans (by norm_num)
    exact_mod_cast hdz
  norm_num at hW hQ hP
  unfold ClassCosts.ShapeIII FreeMoments.charge
  exact ⟨by omega,by simpa using hQ,by omega,hd0⟩

#print axioms code_shape
#print axioms single_coset_ext
#print axioms rectangle_stat
#print axioms encode_mixed
#print axioms code_unique
#print axioms code_statistics
#print axioms countIV
end PathUAM.Noncentral35Count
