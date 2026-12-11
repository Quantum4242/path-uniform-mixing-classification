import PathUAM.PathZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZNoncentral35Count

/-! DP I §3.2, §4: exact statistics and cardinality bound for the
ambient two-opposite-5-cycle family. Coverage by this encoding is a
separate obligation, not assumed for arbitrary short spectral relations. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.TypeICount
open OddCyclicLift ComponentDecomposition CosetArrayTransport Noncentral35Transport

abbrev Code (g : ℕ) := Fin (g/2) × Fin (g/2)

def codeVec (m g : ℕ) (k : Code g) : Fin m → ℤ := fun i =>
  if fold g (i.val+1)=k.1.val+1 then 1
  else if fold g (i.val+1)=k.2.val+1 then -1 else 0

def Encodes (m g : ℕ) (c : Fin m → ℤ) (k : Code g) : Prop :=
  k.1 ≠ k.2 ∧ c = codeVec m g k

/-- Transport the statistic of a constant coefficient on one complete
inverse 5-coset pair to the five coordinates in its spectral half. -/
theorem orbit_stat (m g r : ℕ) (hn : 2*m+1=g*5) (hr : 0<r) (hR : 2*r<g)
    (A : ℤ) (F : ℤ → ℤ) (hF : F 0=0) :
    (∑ i : Fin m, if fold g (i.val+1)=r then F A else 0)=5*F A := by
  have hg : 0<g := by omega
  have hrr : r<g := by omega
  let c : Fin m → ℤ := fun _ => A
  have hc (j : Fin (2*m+1)) (hj : j.val%g=r) : lift m c j=A := by
    have hnz : j.val≠0 := by intro hz; simp [hz] at hj; omega
    obtain ⟨⟨i,b⟩,rfl⟩ := idx_surj_nonzero m j hnz
    rw [lift_idx]
  calc
    _ = ∑ i : Fin m, F (component m g r c i) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : fold g (i.val+1)=r <;> simp [component,h,c,hF]
    _ = ∑ j : Fin (2*m+1), if j.val%g=r then F (lift m c j) else 0 :=
      (coset_component_stat m g 5 r hg hn hr hR c F hF).symm
    _ = ∑ j : Fin (2*m+1), if j.val%g=r then F A else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j.val%g=r <;> simp [hj,hc]
    _ = ∑ _i : Fin 5, F A := coset_sum (2*m+1) g 5 r hn hrr (fun _ => F A)
    _ = 5*F A := by simp [nsmul_eq_mul]

/-- The two different folded residue labels have disjoint support. -/
theorem statistics (m g : ℕ) (hn : 2*m+1=g*5) (c : Fin m → ℤ)
    (k : Code g) (hk : Encodes m g c k) (F : ℤ → ℤ) (hF : F 0=0) :
    (∑ i : Fin m, F (c i))=5*F 1+5*F (-1) := by
  have hg : g%2=1 := by omega
  have hr : 0<k.1.val+1 := by omega
  have hs : 0<k.2.val+1 := by omega
  have hR : 2*(k.1.val+1)<g := by have := k.1.isLt; omega
  have hS : 2*(k.2.val+1)<g := by have := k.2.isLt; omega
  have hne : k.1.val+1≠k.2.val+1 := by
    intro he
    apply hk.1
    apply Fin.ext
    change k.1.val = k.2.val
    omega
  rw [hk.2]
  have he (i : Fin m) : F (codeVec m g k i)=
      (if fold g (i.val+1)=k.1.val+1 then F 1 else 0)+
      (if fold g (i.val+1)=k.2.val+1 then F (-1) else 0) := by
    by_cases h₁ : fold g (i.val+1)=k.1.val+1
    · have h₂ : fold g (i.val+1)≠k.2.val+1 := by omega
      simp only [codeVec,if_pos h₁,if_neg h₂,add_zero]
    · by_cases h₂ : fold g (i.val+1)=k.2.val+1
      · simp only [codeVec,if_neg h₁,if_pos h₂,zero_add]
      · simp only [codeVec,if_neg h₁,if_neg h₂,hF,add_zero]
  simp_rw [he,Finset.sum_add_distrib]
  rw [orbit_stat m g _ hn hr hR 1 F hF,orbit_stat m g _ hn hs hS (-1) F hF]

/-- Feed the encoded family into the existing Type I cost estimate. -/
theorem shape (m g : ℕ) (hn : 2*m+1=g*5) (c : Fin m → ℤ)
    (k : Code g) (hk : Encodes m g c k) : ClassCosts.ShapeI c := by
  have hstat := statistics m g hn c k hk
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
  have neg : ((TargetCounts.negative c).card : ℤ) = ∑ i, if c i<0 then 1 else 0 := by
    rw [TargetCounts.negative,Finset.card_eq_sum_ones,Nat.cast_sum,Finset.sum_filter]
    simp
  have hW := hw.trans (hstat (fun z => |z|) (by norm_num))
  have hQ := hstat id rfl
  have hP := pos.trans (hstat (fun z => if 0<z then 1 else 0) (by norm_num))
  have hN := neg.trans (hstat (fun z => if z<0 then 1 else 0) (by norm_num))
  norm_num at hW hQ hP hN
  unfold ClassCosts.ShapeI FreeMoments.charge
  exact ⟨by omega,by simpa using hQ,by omega,by omega⟩

/-- The ordered pair of labels determines the full ambient vector.
The slightly weaker bound P² already gives the exact budget m²/25. -/
theorem countI (m g : ℕ) (hn : 2*m+1=g*5) (S : Finset (Fin m → ℤ))
    (hS : ∀ c ∈ S, ∃ k : Code g, Encodes m g c k) : 25*S.card≤m^2 := by
  classical
  let f : (↥S) → Code g := fun c => Classical.choose (hS c.val c.property)
  have hf (c : ↥S) : Encodes m g c.val (f c) := Classical.choose_spec (hS c.val c.property)
  have hinj : Function.Injective f := by
    intro c d he
    apply Subtype.ext
    have hd := (hf d).2
    rw [← he] at hd
    exact (hf c).2.trans hd.symm
  have hcard := Fintype.card_le_of_injective f hinj
  have hN : S.card≤(g/2)*(g/2) := by simpa [Code,Fintype.card_prod] using hcard
  have hP : 5*(g/2)≤m := by omega
  calc
    25*S.card ≤ 25*((g/2)*(g/2)) := Nat.mul_le_mul_left _ hN
    _ = (5*(g/2))*(5*(g/2)) := by ring
    _ ≤ m*m := Nat.mul_le_mul hP hP
    _ = m^2 := by ring

/-- A pair of opposite complete five-cycles in positive canonical
residue coordinates is covered by the finite coding family. -/
theorem encode (m g r s : ℕ) (hr : 0<r) (hs : 0<s) (hR : 2*r<g) (hS : 2*s<g)
    (hne : r≠s) (c : Fin m → ℤ)
    (hc : ∀ i, c i=if fold g (i.val+1)=r then 1 else if fold g (i.val+1)=s then -1 else 0) :
    ∃ k : Code g, Encodes m g c k := by
  let k : Code g := (⟨r-1,by omega⟩,⟨s-1,by omega⟩)
  have h₁ : k.1.val+1=r := by change r-1+1=r; omega
  have h₂ : k.2.val+1=s := by change s-1+1=s; omega
  refine ⟨k,?_,?_⟩
  · intro he
    apply hne
    rw [← h₁,← h₂,he]
  · funext i
    simpa only [codeVec,h₁,h₂] using hc i

#print axioms orbit_stat
#print axioms statistics
#print axioms shape
#print axioms countI
#print axioms encode
end PathUAM.TypeICount
