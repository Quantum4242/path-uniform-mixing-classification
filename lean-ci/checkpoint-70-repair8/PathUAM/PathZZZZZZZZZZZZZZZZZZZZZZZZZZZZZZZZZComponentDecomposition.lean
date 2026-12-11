import PathUAM.PathZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZComponent35Short

/-! DP I §3.4: partition the actual spectral relation into reflection
orbits of cosets, and derive the two-component budget from the already
certified spectral gap. No lower bound on components is postulated. -/
namespace PathUAM.ComponentDecomposition
open scoped BigOperators
open OddCyclicLift OddMoments BlockLocalization FreeMoments

/-- Canonical label of an inverse pair of residues. -/
def fold (g x : ℕ) : ℕ := min (x % g) (g - x % g)

theorem fold_pair (n g d x y : ℕ) (hg : 0 < g) (hn : n=g*d)
    (hxy : x+y=n) : fold g x = fold g y := by
  have hx := Nat.mod_lt x hg
  have hy := Nat.mod_lt y hg
  have hz : (x%g+y%g)%g=0 := by
    rw [← Nat.add_mod, hxy, hn]
    simp
  obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero hz
  have hkl : k<2 := by
    by_contra! h
    have hh : g * 2 ≤ g * k := Nat.mul_le_mul_left g h
    omega
  have hs : x%g+y%g=0 ∨ x%g+y%g=g := by
    have h : k=0 ∨ k=1 := by omega
    rcases h with rfl|rfl
    · left; simpa using hk
    · right; simpa using hk
  unfold fold
  rcases hs with hs|hs
  · have h1 : x%g=0 := by omega
    have h2 : y%g=0 := by omega
    rw [h1,h2]
  · have h1 : g-x%g=y%g := by omega
    have h2 : g-y%g=x%g := by omega
    rw [h1,h2,min_comm]

/-- Restrict a spectral coefficient vector to one inverse pair of cosets. -/
def component (m g r : ℕ) (c : Fin m → ℤ) : Fin m → ℤ :=
  fun i => if fold g (i.val+1)=r then c i else 0

theorem lift_component (m g d r : ℕ) (c : Fin m → ℤ)
    (hg : 0<g) (hn : 2*m+1=g*d) (j : Fin (2*m+1)) :
    lift m (component m g r c) j = if fold g j.val=r then lift m c j else 0 := by
  by_cases hj : j.val=0
  · have he : j=0 := by
      apply Fin.ext
      change j.val = 0
      exact hj
    subst j
    simp [lift_zero]
  · obtain ⟨⟨i,b⟩,rfl⟩ := idx_surj_nonzero m j hj
    rw [lift_idx,lift_idx]
    cases b
    · rfl
    · have he : fold g (i.val+1) = fold g (2*m+1-(i.val+1)) :=
        fold_pair (2*m+1) g d _ _ hg hn (by have := i.isLt; omega)
      change (if fold g (i.val+1)=r then c i else 0) =
        if fold g (2*m+1-(i.val+1))=r then c i else 0
      rw [he]

/-- Generic finite residue-fiber sum; no enumeration of the ambient modulus. -/
theorem sum_fibers {I G : Type*} [Fintype I] [AddCommMonoid G]
    (g : ℕ) (k : I → ℕ) (hk : ∀ i, k i<g) (f : I → G) :
    (∑ r ∈ Finset.range g, ∑ i : I, if k i=r then f i else 0) = ∑ i, f i := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (k i)]
  · simp
  · intro r _ hr
    simp [Ne.symm hr]
  · intro hn
    exact False.elim (hn (Finset.mem_range.mpr (hk i)))

/-- A zero-preserving coefficient statistic splits exactly across the
reflection orbits, in particular absolute weight and charge. -/
theorem component_statistic {G : Type*} [AddCommMonoid G]
    (m g : ℕ) (hg : 0<g) (c : Fin m → ℤ) (F : ℤ → G) (hF : F 0=0) :
    (∑ r ∈ Finset.range g, ∑ i : Fin m, F (component m g r c i)) =
      ∑ i : Fin m, F (c i) := by
  have hk (i : Fin m) : fold g (i.val+1)<g :=
    lt_of_le_of_lt (min_le_left _ _) (Nat.mod_lt _ hg)
  have he (r : ℕ) (i : Fin m) : F (component m g r c i) =
      if fold g (i.val+1)=r then F (c i) else 0 := by
    by_cases h : fold g (i.val+1)=r <;> simp [component,h,hF]
  simp_rw [he]
  exact sum_fibers g (fun i : Fin m => fold g (i.val+1)) hk (fun i => F (c i))

/-- Exact real-frequency to cyclic-root identity, also for nonvanishing
frequencies; used in the converse direction for each component. -/
theorem full_root_identity (m : ℕ) (c : Fin m → ℤ) :
    (∑ j : Fin (2*m+1), term m c j) = (Phase.freq (energy m) c : ℂ) := by
  classical
  let S : Finset (Fin (2*m+1)) := Finset.univ.erase 0
  have hs : S = Finset.univ.image (idx m) := by
    ext j
    constructor
    · intro hj
      have h := (Finset.mem_erase.mp hj).1
      obtain ⟨x,hx⟩ := idx_surj_nonzero m j (fun hz => h (Fin.ext hz))
      exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,hx⟩
    · intro hj
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_erase.mpr ⟨fun hz => idx_nonzero m x (congrArg Fin.val hz),Finset.mem_univ _⟩
  have hsum := Finset.sum_erase_add (Finset.univ : Finset (Fin (2*m+1)))
    (term m c) (Finset.mem_univ (0 : Fin (2*m+1)))
  change (∑ j ∈ S, term m c j) + term m c 0 = ∑ j, term m c j at hsum
  have h0 : term m c 0=0 := by simp [term,lift_zero]
  rw [h0,add_zero,hs,Finset.sum_image (fun _ _ _ _ he => idx_injective m he),Fintype.sum_prod_type] at hsum
  rw [← hsum]
  unfold Phase.freq
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  simp only [term,lift_idx]
  rw [paired_energy]
  simp [idx,root] <;> ring

/-- Every component is a real spectral zero relation if the original
cyclic sum vanishes separately on each residue coset. -/
theorem component_zero (m g d r : ℕ) (c : Fin m → ℤ) (hg : 0<g)
    (hn : 2*m+1=g*d)
    (hz : ∀ t : ℕ, (∑ j ∈ support m c, if j.val%g=t then term m c j else 0)=0) :
    Phase.freq (energy m) (component m g r c)=0 := by
  have hterm (j : Fin (2*m+1)) : term m (component m g r c) j =
      if fold g j.val=r then term m c j else 0 := by
    unfold term
    rw [lift_component m g d r c hg hn]
    split_ifs <;> simp
  have hf (t : ℕ) : (∑ j : Fin (2*m+1), if j.val%g=t then
      (if fold g j.val=r then term m c j else 0) else 0)=0 := by
    have ht : (∑ j : Fin (2*m+1), if j.val%g=t then term m c j else 0)=0 :=
      (CosetArrayTransport.extend_coset m c g t).trans (hz t)
    by_cases h : min t (g-t)=r
    · calc
        _ = ∑ j : Fin (2*m+1), if j.val%g=t then term m c j else 0 := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : j.val%g=t <;> simp [hj,fold,h]
        _ = 0 := ht
    · apply Finset.sum_eq_zero
      intro j _
      by_cases hj : j.val%g=t <;> simp [hj,fold,h]
  have hs := sum_fibers g (fun j : Fin (2*m+1) => j.val%g)
    (fun j => Nat.mod_lt _ hg) (fun j => if fold g j.val=r then term m c j else 0)
  simp only [hf,Finset.sum_const_zero] at hs
  have hh := full_root_identity m (component m g r c)
  simp_rw [hterm] at hh
  have hc : (Phase.freq (energy m) (component m g r c) : ℂ)=0 := hh.symm.trans hs.symm
  exact_mod_cast hc

/-- With the actual 35-block hypotheses, every nonempty component costs
at least five spectral units; no independent component gap is assumed. -/
theorem component_lower (m g r : ℕ) (c : Fin m → ℤ)
    (hg : 0<g) (hn : 2*m+1=g*35) (h3 : ¬ 3 ∣ 2*m+1)
    (hz : ∀ t : ℕ, (∑ j ∈ support m c, if j.val%g=t then term m c j else 0)=0)
    (h : component m g r c ≠ 0) : 5 ≤ weight (component m g r c) := by
  by_contra! hsmall
  exact h (real_gap m h3 _ (by omega) (component_zero m g 35 r c hg hn hz))

private theorem budget_card_arith (n total : ℕ) (hn : 5*n ≤ total)
    (ht : total ≤ 10) : n ≤ 2 := by omega

private theorem budget_weight_arith (n rest a total : ℕ)
    (hn : n=2) (hrest : 5*(n-1) ≤ rest) (ha : 5 ≤ a)
    (hs : rest+a=total) (ht : total≤10) : a=5 := by omega

/-- All nonzero components occur at at most two labels; if there are
exactly two, both have weight five. -/
theorem component_budget (m g : ℕ) (c : Fin m → ℤ) (hg : 0<g)
    (hn : 2*m+1=g*35) (h3 : ¬ 3 ∣ 2*m+1) (hb : weight c≤10)
    (hz : ∀ t : ℕ, (∑ j ∈ support m c, if j.val%g=t then term m c j else 0)=0) :
    let R := (Finset.range g).filter (fun r => component m g r c ≠ 0)
    R.card ≤ 2 ∧ (R.card=2 → ∀ r ∈ R, weight (component m g r c)=5) := by
  classical
  let R := (Finset.range g).filter (fun r => component m g r c ≠ 0)
  have htotal : (∑ r ∈ R, weight (component m g r c))=weight c := by
    have h := component_statistic m g hg c Int.natAbs (by decide)
    change (∑ r ∈ Finset.range g, weight (component m g r c))=weight c at h
    rw [← h]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro r hr hnr
    have h0 : component m g r c=0 := by
      by_contra hh
      exact hnr (Finset.mem_filter.mpr ⟨hr,hh⟩)
    simp [h0,weight]
  have hlow (r : ℕ) (hr : r ∈ R) : 5≤weight (component m g r c) :=
    component_lower m g r c hg hn h3 hz (Finset.mem_filter.mp hr).2
  have hcard : 5*R.card ≤ ∑ r ∈ R, weight (component m g r c) := by
    simpa [Finset.sum_const,mul_comm] using
      (Finset.sum_le_sum (s := R) (f := fun _ => (5:ℕ)) (g := fun r => weight (component m g r c)) hlow)
  change R.card ≤ 2 ∧ (R.card=2 → ∀ r ∈ R, weight (component m g r c)=5)
  refine ⟨budget_card_arith R.card (weight c) (hcard.trans htotal.le) hb,?_⟩
  intro he r hr
  have hrest : 5*(R.erase r).card ≤ ∑ t ∈ R.erase r, weight (component m g t c) := by
    simpa [Finset.sum_const,mul_comm] using
      (Finset.sum_le_sum (s := R.erase r) (f := fun _ => (5:ℕ))
        (g := fun t => weight (component m g t c)) (fun t ht => hlow t (Finset.mem_erase.mp ht).2))
  have hcr := Finset.card_erase_of_mem hr
  have hs := Finset.sum_erase_add R (fun t => weight (component m g t c)) hr
  have hp := hlow r hr
  rw [hcr] at hrest
  exact budget_weight_arith R.card _ _ (weight c) he hrest hp (hs.trans htotal) hb

#print axioms fold_pair
#print axioms lift_component
#print axioms sum_fibers
#print axioms component_statistic
#print axioms full_root_identity
#print axioms component_zero
#print axioms component_lower
#print axioms component_budget
end PathUAM.ComponentDecomposition
