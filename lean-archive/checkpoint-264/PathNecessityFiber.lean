import PathUAM.PathNecessityCosine

/-! Fold each spectral pair into a single edge of the complete cosine grid.
The only ambiguity of the edge is the physically required swap/reflection.
This is the finite-index half of forced coherence. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.Necessity
open Spectrum

def gapLow {N : ℕ} (r s : Fin N) : Fin (N+2) :=
  ⟨max r.val s.val - min r.val s.val, by have := r.isLt; have := s.isLt; omega⟩

def gapHigh {N : ℕ} (r s : Fin N) : Fin (N+2) :=
  ⟨min (r.val+s.val+2) (2*(N+1)-(r.val+s.val+2)),
    by have := r.isLt; have := s.isLt; omega⟩

theorem gap_order {N : ℕ} (r s : Fin N) : gapLow r s < gapHigh r s := by
  change max r.val s.val - min r.val s.val <
    min (r.val+s.val+2) (2*(N+1)-(r.val+s.val+2))
  have := r.isLt
  have := s.isLt
  omega

theorem gap_low_symm {N : ℕ} (r s : Fin N) : gapLow r s=gapLow s r := by
  apply Fin.ext
  simp [gapLow,max_comm,min_comm]

theorem gap_high_symm {N : ℕ} (r s : Fin N) : gapHigh r s=gapHigh s r := by
  apply Fin.ext
  simp [gapHigh,Nat.add_comm r.val s.val]

theorem gap_fiber_ordered {N : ℕ} (r s u v : Fin N) (hrs : r≤s) (huv : u≤v)
    (ha : gapLow r s=gapLow u v) (hb : gapHigh r s=gapHigh u v) :
    (r=u ∧ s=v) ∨ (r=v.rev ∧ s=u.rev) := by
  have ha' := congrArg (fun i : Fin (N+2) => i.val) ha
  have hb' := congrArg (fun i : Fin (N+2) => i.val) hb
  change max r.val s.val - min r.val s.val =
      max u.val v.val - min u.val v.val at ha'
  change min (r.val+s.val+2) (2*(N+1)-(r.val+s.val+2)) =
      min (u.val+v.val+2) (2*(N+1)-(u.val+v.val+2)) at hb'
  have hr := r.isLt
  have hs := s.isLt
  have hu := u.isLt
  have hv := v.isLt
  have hrv : r.val≤s.val := hrs
  have huv' : u.val≤v.val := huv
  simp only [← Fin.val_inj,Fin.val_rev]
  omega

theorem gap_fiber {N : ℕ} (r s u v : Fin N)
    (ha : gapLow r s=gapLow u v) (hb : gapHigh r s=gapHigh u v) :
    (r=u ∧ s=v) ∨ (r=v ∧ s=u) ∨
    (r=u.rev ∧ s=v.rev) ∨ (r=v.rev ∧ s=u.rev) := by
  rcases le_total r s with h1|h1 <;> rcases le_total u v with h2|h2
  · rcases gap_fiber_ordered r s u v h1 h2 ha hb with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
  · rw [gap_low_symm u v] at ha
    rw [gap_high_symm u v] at hb
    rcases gap_fiber_ordered r s v u h1 h2 ha hb with h|h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · rw [gap_low_symm r s] at ha
    rw [gap_high_symm r s] at hb
    rcases gap_fiber_ordered s r u v h1 h2 ha hb with ⟨h,h'⟩|⟨h,h'⟩
    · exact Or.inr (Or.inl ⟨h',h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h',h⟩))
  · rw [gap_low_symm r s,gap_low_symm u v] at ha
    rw [gap_high_symm r s,gap_high_symm u v] at hb
    rcases gap_fiber_ordered s r v u h1 h2 ha hb with ⟨h,h'⟩|⟨h,h'⟩
    · exact Or.inl ⟨h',h⟩
    · exact Or.inr (Or.inr (Or.inr ⟨h',h⟩))

theorem gap_fiber_constant {N : ℕ} (D : Fin N → Fin N → ℝ)
    (hs : ∀ r s,D r s=D s r) (hr : ∀ r s,D r.rev s.rev=D r s)
    (r s u v : Fin N) (ha : gapLow r s=gapLow u v) (hb : gapHigh r s=gapHigh u v) :
    D r s=D u v := by
  rcases gap_fiber r s u v ha hb with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact hs _ _
  · exact hr _ _
  · rw [hr,hs]

end PathUAM.Necessity
#print axioms PathUAM.Necessity.gap_order
#print axioms PathUAM.Necessity.gap_low_symm
#print axioms PathUAM.Necessity.gap_high_symm
#print axioms PathUAM.Necessity.gap_fiber_ordered
#print axioms PathUAM.Necessity.gap_fiber
#print axioms PathUAM.Necessity.gap_fiber_constant
