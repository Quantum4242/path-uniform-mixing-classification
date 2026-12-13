import PathUAM.PathNecessityFolded
import PathUAM.PathNecessityOddCollision

/-! Connect the folded cosine tensor to the physical sine projectors.
The two endpoint rows vanish and require no new moment assumptions. -/
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace PathUAM.Necessity
open Spectrum

def gridWave {N : ℕ} (i : Fin (N+2)) (r : Fin N) : ℝ :=
  Real.sin ((i.val:ℝ)*angle r)

theorem edge_value_wave {N : ℕ} (r s : Fin N) (i : Fin (N+2)) :
    edgeValue r s i = 2*gridWave i r*gridWave i s := by
  have hlo : cosineNode (N+1) i (gapLow r s) =
      Real.cos ((i.val:ℝ)*angle r-(i.val:ℝ)*angle s) := by
    unfold cosineNode gapLow angle
    dsimp only
    by_cases h : s.val ≤ r.val
    · rw [max_eq_left h, min_eq_right h, Nat.cast_sub h]
      push_cast
      congr 1
      ring
    · have h' : r.val ≤ s.val := by omega
      rw [max_eq_right h', min_eq_left h', Nat.cast_sub h']
      apply Eq.trans _ (Real.cos_neg _)
      congr 1
      push_cast
      ring
  have hhi : cosineNode (N+1) i (gapHigh r s) =
      Real.cos ((i.val:ℝ)*angle r+(i.val:ℝ)*angle s) := by
    unfold cosineNode gapHigh angle
    dsimp only
    by_cases h : r.val+s.val+2 ≤ 2*(N+1)-(r.val+s.val+2)
    · rw [min_eq_left h]
      push_cast
      congr 1
      ring
    · have h' : 2*(N+1)-(r.val+s.val+2) ≤ r.val+s.val+2 := by omega
      have hsub : r.val+s.val+2 ≤ 2*(N+1) := by
        have := r.isLt
        have := s.isLt
        omega
      rw [min_eq_right h',Nat.cast_sub hsub]
      apply Eq.trans _ (Real.cos_nat_mul_two_pi_sub _ i.val)
      congr 1
      push_cast
      field_simp <;> ring
  unfold edgeValue gridWave
  rw [hlo,hhi,Real.cos_sub,Real.cos_add]
  ring

theorem grid_wave_endpoint {N : ℕ} (i : Fin (N+2)) (r : Fin N)
    (h : i.val=0 ∨ i.val=N+1) : gridWave i r=0 := by
  rcases h with h|h
  · simp [gridWave,h]
  · unfold gridWave angle
    rw [h]
    have he : (((N+1:ℕ):ℝ))*(((r.val+1:ℕ):ℝ)*Real.pi/(N+1)) =
        ((r.val+1:ℕ):ℝ)*Real.pi := by push_cast; field_simp
    rw [he]
    exact Real.sin_nat_mul_pi (r.val+1)

theorem target_gram_symm {N : ℕ} (r s : Fin N) : targetGram r s=targetGram s r := by
  unfold targetGram delta
  rw [mul_comm (signMode r) (signMode s)]
  by_cases h : r=s
  · subst s; rfl
  · simp [h,Ne.symm h]

theorem target_gram_reflected {N : ℕ} (r s : Fin N) :
    targetGram r.rev s.rev=targetGram r s := by
  have hpar : (r.rev.val+s.rev.val)%2=(r.val+s.val)%2 := by
    simp only [Fin.val_rev]
    have := r.isLt
    have := s.isLt
    omega
  have hsign : signMode r.rev*signMode s.rev=signMode r*signMode s := by
    by_cases h : (r.val+s.val)%2=0
    · rw [sign_pair_even r s h,sign_pair_even r.rev s.rev (hpar.trans h)]
    · have h' : (r.val+s.val)%2=1 := by omega
      rw [sign_pair_odd r s h',sign_pair_odd r.rev s.rev (hpar.trans h')]
  have hdelta : delta r.rev s.rev=delta r s := by
    unfold delta
    by_cases h : r=s
    · subst s; simp
    · have h' : r.rev ≠ s.rev := fun e => h (by simpa using congrArg Fin.rev e)
      simp [h,h']
  unfold targetGram
  rw [hdelta,hsign]

theorem uniform_forces_coherence {N : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hu : ∀ i j : Fin N, (∫ t, Walk.mixing N t i j ∂μ)=1/(N:ℝ)) :
    Forced (N := N) μ := by
  classical
  let D (r s : Fin N) := coherence μ r s-targetGram r s
  have hs (r s : Fin N) : D r s=D s r := by
    dsimp [D]; rw [coherence_symm μ r s,target_gram_symm r s]
  have hr (r s : Fin N) : D r.rev s.rev=D r s := by
    dsimp [D]; rw [coherence_reflected,target_gram_reflected]
  have hz (i j : Fin (N+2)) : ∑ p : Fin N × Fin N,
      D p.1 p.2*edgeValue p.1 p.2 i*edgeValue p.1 p.2 j=0 := by
    by_cases hi : i.val=0 ∨ i.val=N+1
    · simp [edge_value_wave,grid_wave_endpoint i _ hi]
    by_cases hj : j.val=0 ∨ j.val=N+1
    · simp [edge_value_wave,grid_wave_endpoint j _ hj]
    let u : Fin N := ⟨i.val-1,by have := i.isLt; omega⟩
    let v : Fin N := ⟨j.val-1,by have := j.isLt; omega⟩
    have hu' : u.val+1=i.val := by dsimp [u]; omega
    have hv' : v.val+1=j.val := by dsimp [v]; omega
    have hpoint (r s : Fin N) : D r s*edgeValue r s i*edgeValue r s j =
        ((N:ℝ)+1)^2*(projector r u v*projector s u v*D r s) := by
      rw [edge_value_wave,edge_value_wave]
      unfold gridWave projector
      rw [sine_symmetric r u,sine_symmetric r v,sine_symmetric s u,sine_symmetric s v]
      unfold wave
      rw [hu',hv']
      field_simp <;> ring
    rw [Fintype.sum_prod_type]
    simp_rw [hpoint, ← Finset.mul_sum]
    have hlin : ∑ r : Fin N, ∑ s : Fin N,
        projector r u v*projector s u v*D r s=0 :=
      uniform_linear_constraints μ hu u v
    rw [hlin,mul_zero]
  intro r s
  exact sub_eq_zero.mp (folded_uniqueness D hs hr hz r s)

theorem collision_excludes_uniform {N : ℕ} (hN : 0<N) (hc : Collision N) :
    ¬Walk.UniformAverageMixing N := by
  rintro ⟨μ,hμ,hu⟩
  letI := hμ
  exact collision_excludes_forced hN hc μ (uniform_forces_coherence μ hu)

theorem necessary_arithmetic {q : ℕ} (hq : 3≤q)
    (h : Walk.UniformAverageMixing (q-1)) :
    (¬15∣q) ∧ (¬21∣q) ∧ ((¬6∣q) ∨ q=6) := by
  have hsix (m : ℕ) (hm : 2≤m) (he : q=6*m) : False := by
    subst q
    exact collision_excludes_uniform (by omega) (collision_six m hm) h
  refine ⟨?_,?_,?_⟩
  · rintro ⟨k,hk⟩
    by_cases hp : k%2=1
    · rw [hk] at h
      exact collision_excludes_uniform (by omega) (collision_15_odd k hp) h
    · exact hsix (5*(k/2)) (by omega) (by omega)
  · rintro ⟨k,hk⟩
    by_cases hp : k%2=1
    · rw [hk] at h
      exact collision_excludes_uniform (by omega) (collision_21_odd k hp) h
    · exact hsix (7*(k/2)) (by omega) (by omega)
  · by_cases hd : 6∣q
    · right
      obtain ⟨k,hk⟩ := hd
      by_contra hn
      exact hsix k (by omega) hk
    · exact Or.inl hd

end PathUAM.Necessity
#print axioms PathUAM.Necessity.edge_value_wave
#print axioms PathUAM.Necessity.grid_wave_endpoint
#print axioms PathUAM.Necessity.target_gram_symm
#print axioms PathUAM.Necessity.target_gram_reflected
#print axioms PathUAM.Necessity.uniform_forces_coherence
#print axioms PathUAM.Necessity.collision_excludes_uniform
#print axioms PathUAM.Necessity.necessary_arithmetic
