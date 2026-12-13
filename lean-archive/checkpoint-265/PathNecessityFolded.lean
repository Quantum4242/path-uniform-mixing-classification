import PathUAM.PathNecessityFiber

/-! Recover the spectral-pair coefficients from the folded cosine
differences. Repeated edges are exactly the swap/reflection fibers;
their contributions have the same value, so cancellation is impossible. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.Necessity

def edgeValue {N : ℕ} (r s : Fin N) (i : Fin (N+2)) : ℝ :=
  cosineNode (N+1) i (gapLow r s)-cosineNode (N+1) i (gapHigh r s)

theorem edge_value_expansion {N : ℕ} (r s : Fin N) (i : Fin (N+2)) :
    edgeValue r s i = ∑ a, incidence (gapLow r s) (gapHigh r s) a * cosineNode (N+1) i a := by
  classical
  simp [edgeValue,incidence,sub_mul,Finset.sum_sub_distrib,ite_mul]

def foldedCoeff {N : ℕ} (D : Fin N → Fin N → ℝ) (a b : Fin (N+2)) : ℝ :=
  ∑ p : Fin N × Fin N, D p.1 p.2 *
    incidence (gapLow p.1 p.2) (gapHigh p.1 p.2) a *
    incidence (gapLow p.1 p.2) (gapHigh p.1 p.2) b

theorem folded_expansion {N : ℕ} (D : Fin N → Fin N → ℝ)
    (i j : Fin (N+2)) :
    (∑ a,∑ b,foldedCoeff D a b*cosineNode (N+1) i a*cosineNode (N+1) j b) =
      ∑ p : Fin N × Fin N,D p.1 p.2*edgeValue p.1 p.2 i*edgeValue p.1 p.2 j := by
  classical
  let T (a b : Fin (N+2)) (p : Fin N × Fin N) : ℝ :=
    D p.1 p.2 * incidence (gapLow p.1 p.2) (gapHigh p.1 p.2) a *
    incidence (gapLow p.1 p.2) (gapHigh p.1 p.2) b *
    cosineNode (N+1) i a * cosineNode (N+1) j b
  calc
    _ = ∑ a,∑ b,∑ p,T a b p := by simp only [foldedCoeff,T,Finset.sum_mul]
    _ = ∑ a,∑ p,∑ b,T a b p := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = ∑ p,∑ a,∑ b,T a b p := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      rw [edge_value_expansion,edge_value_expansion]
      calc
        (∑ a,∑ b,T a b p) =
            ∑ a,(D p.1 p.2*(incidence (gapLow p.1 p.2) (gapHigh p.1 p.2) a *
              cosineNode (N+1) i a)) *
              (∑ b,incidence (gapLow p.1 p.2) (gapHigh p.1 p.2) b * cosineNode (N+1) j b) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b _
          dsimp [T]
          ring
        _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]

theorem folded_edge_recovery {N : ℕ} (D : Fin N → Fin N → ℝ)
    (hs : ∀ r s,D r s=D s r) (hr : ∀ r s,D r.rev s.rev=D r s)
    (r s : Fin N) (h : foldedCoeff D (gapLow r s) (gapHigh r s)=0) :
    D r s=0 := by
  classical
  let a := gapLow r s
  let b := gapHigh r s
  let F : Finset (Fin N × Fin N) := Finset.univ.filter
    (fun p => gapLow p.1 p.2=a ∧ gapHigh p.1 p.2=b)
  have hmem : (r,s)∈F := by simp [F,a,b]
  have hcard : 0<F.card := Finset.card_pos.mpr ⟨(r,s),hmem⟩
  have he : foldedCoeff D a b = ∑ p∈F,-D r s := by
    unfold foldedCoeff
    simp only [F,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    rw [mul_assoc,incidence_offdiag _ _ _ _ (gap_order p.1 p.2) (gap_order r s)]
    by_cases hp : gapLow p.1 p.2=a ∧ gapHigh p.1 p.2=b
    · have hD : D p.1 p.2=D r s := gap_fiber_constant D hs hr p.1 p.2 r s hp.1 hp.2
      simp [hp,hD]
    · simp [hp]
  change foldedCoeff D a b=0 at h
  rw [he] at h
  simp only [Finset.sum_const,nsmul_eq_mul] at h
  have hc : (F.card:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hcard)
  exact neg_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hc)

theorem folded_uniqueness {N : ℕ} (D : Fin N → Fin N → ℝ)
    (hs : ∀ r s,D r s=D s r) (hr : ∀ r s,D r.rev s.rev=D r s)
    (h : ∀ i j : Fin (N+2), ∑ p : Fin N × Fin N,
      D p.1 p.2*edgeValue p.1 p.2 i*edgeValue p.1 p.2 j=0) :
    ∀ r s,D r s=0 := by
  have hC : ∀ a b,foldedCoeff D a b=0 := by
    apply cosine_tensor_coefficients (N+1) (foldedCoeff D)
    intro i j
    rw [folded_expansion]
    exact h i j
  intro r s
  exact folded_edge_recovery D hs hr r s (hC _ _)

end PathUAM.Necessity
#print axioms PathUAM.Necessity.edge_value_expansion
#print axioms PathUAM.Necessity.folded_expansion
#print axioms PathUAM.Necessity.folded_edge_recovery
#print axioms PathUAM.Necessity.folded_uniqueness
