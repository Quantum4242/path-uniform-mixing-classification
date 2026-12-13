import PathUAM.PathGridEvenTransport
import PathUAM.PathEvenGlobalCover

/-! The existing exhaustive short-relation cover excludes every nonzero
relation when the two small odd prime divisors cannot support a block. -/
noncomputable section
namespace PathUAM.Classification
open EvenParity EvenPrimePairMass EvenGlobalCover EvenLargeMixedCount

private theorem component_size {m p A : ℕ} {c : Fin m → ℤ} {S : Finset (Fin m)}
    (h : Component c S p A) : p ∣ modulus m ∧ 3*p ≤ modulus m := by
  obtain ⟨g,r,hn,hr,K,hp,h5,h0,h2,_⟩ := h
  refine ⟨⟨g,hn.trans (Nat.mul_comm _ _)⟩,?_⟩
  rw [hn]
  have hg : 3≤g := by omega
  exact Nat.mul_le_mul_right p hg

private theorem large_divisor {m r s : ℕ} {c : Fin m → ℤ}
    (h : LargeBlock c r s) : (2*r+1) ∣ modulus m ∧
      (2*r+1)*(2*s+1) ≤ modulus m := by
  obtain ⟨g,t,C,hn,ht,_⟩ := h
  refine ⟨⟨g*(2*s+1),by rw [hn]; ring⟩,?_⟩
  rw [hn]
  have hg : 1≤g := by omega
  simpa only [one_mul] using Nat.mul_le_mul_right ((2*r+1)*(2*s+1)) hg

theorem even_relation_free_of_small_prime_exclusion (m : ℕ)
    (h3 : ¬3∣modulus m)
    (h5 : ¬5∣modulus m ∨ modulus m≤10)
    (h7 : ¬7∣modulus m ∨ modulus m≤14)
    (c : Fin m → ℤ) (hw : OddMoments.weight c≤10)
    (hz : Phase.freq (EvenParity.energy m) c=0) : c=0 := by
  classical
  by_contra hn
  have hc : ∃ i,c i≠0 := by
    by_contra! h
    exact hn (funext h)
  have no5 : ¬(5∣modulus m ∧ 15≤modulus m) := by
    rintro ⟨hd,hq⟩
    rcases h5 with h|h
    · exact h hd
    · omega
  have no7 : ¬(7∣modulus m ∧ 21≤modulus m) := by
    rintro ⟨hd,hq⟩
    rcases h7 with h|h
    · exact h hd
    · omega
  rcases relation_cover Finset.univ c (fun _ _ => Finset.mem_univ _) h3 hw hz hc with h|h|h|h|h|h|h|h|h|h
  · obtain ⟨S,_,hC,_⟩ := h
    exact no5 (component_size hC)
  · obtain ⟨S,_,hC,_⟩ := h
    exact no5 (component_size hC)
  · obtain ⟨S,_,hC,_⟩ := h
    exact no7 (component_size hC)
  · obtain ⟨S,T,_,_,_,hC,_,_⟩ := h
    exact no5 (component_size hC)
  · obtain ⟨g,t,C,hR,_⟩ := h
    obtain ⟨_,_,_,_,_,hn,ht,_⟩ := hR
    apply no5
    refine ⟨⟨7*g,by rw [hn]; ring⟩,?_⟩
    omega
  · have H := large_divisor h
    exact no5 ⟨H.1,by norm_num at H; omega⟩
  · have H := large_divisor h
    exact no5 ⟨H.1,by norm_num at H; omega⟩
  · have H := large_divisor h
    exact no5 ⟨H.1,by norm_num at H; omega⟩
  · have H := large_divisor h
    exact no7 ⟨H.1,by norm_num at H; omega⟩
  · have H := large_divisor h
    exact no7 ⟨H.1,by norm_num at H; omega⟩

def EvenException (m : ℕ) : Prop :=
  m ∈ ({9,13,19,24,27,34,39,48,49,54,55,64,69} : Finset ℕ)

theorem even_small_arithmetic (m : ℕ) (hm : 4≤m) (hsmall : m<70)
    (h3 : ¬3∣modulus m) :
    EvenException m ∨
      ((¬5∣modulus m ∨ modulus m≤10) ∧ (¬7∣modulus m ∨ modulus m≤14)) := by
  have table : ∀ x : Fin 70, 4≤x.val → ¬3∣modulus x.val →
      EvenException x.val ∨
        ((¬5∣modulus x.val ∨ modulus x.val≤10) ∧
          (¬7∣modulus x.val ∨ modulus x.val≤14)) := by
    unfold EvenException modulus
    decide +kernel
  exact table ⟨m,hsmall⟩ hm h3

theorem even_grid_free (m : ℕ) (hm : 4≤m) (h3 : ¬3∣modulus m)
    (h5 : ¬5∣modulus m ∨ modulus m≤10)
    (h7 : ¬7∣modulus m ∨ modulus m≤14)
    (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ ≠ 0) :
    GridPathReadout.UniformGridMixing (2*m+1) (m*(m+1)+1) t0 δ :=
  GridPathReadout.even_uniform_grid_relation_free m hm
    (even_relation_free_of_small_prime_exclusion m h3 h5 h7) t0 δ hδ hd

end PathUAM.Classification
#print axioms PathUAM.Classification.even_relation_free_of_small_prime_exclusion
#print axioms PathUAM.Classification.even_small_arithmetic
#print axioms PathUAM.Classification.even_grid_free
