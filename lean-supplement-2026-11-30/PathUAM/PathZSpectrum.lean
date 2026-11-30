import PathUAM.PathWalk

/-! The sine basis diagonalizes the actual path adjacency operator. The finite trigonometric sums below establish the reflection and diagonal projector identities used in the path mixing reduction. -/


noncomputable section
open scoped BigOperators
namespace PathUAM.Spectrum

variable {N : ℕ}

def angle (r : Fin N) : ℝ := ((r.val+1 : ℕ) : ℝ) * Real.pi / (N+1)
def value (r : Fin N) := 2 * Real.cos (angle r)
def wave (i r : Fin N) := Real.sin (((i.val+1 : ℕ) : ℝ) * angle r)
def S (N : ℕ) : Matrix (Fin N) (Fin N) ℂ := fun i r => (wave i r : ℂ)

private theorem angle_mem (r : Fin N) : 0 < angle r ∧ angle r < Real.pi := by
  have h : (r.val:ℝ) < N := by exact_mod_cast r.isLt
  unfold angle
  push_cast
  constructor
  · positivity
  · apply (div_lt_iff₀ (by positivity)).2
    nlinarith [mul_pos (sub_pos.mpr h) Real.pi_pos]

private theorem boundary (r : Fin N) : Real.sin (((N+1:ℕ):ℝ)* angle r) = 0 := by
  unfold angle
  push_cast
  rw [show ((N:ℝ)+1)*(((r.val:ℝ)+1)*Real.pi/((N:ℝ)+1)) = ((r.val:ℝ)+1)*Real.pi by field_simp]
  simpa only [Nat.cast_add,Nat.cast_one] using Real.sin_nat_mul_pi (r.val+1)

theorem sine_symmetric (i r : Fin N) : wave i r = wave r i := by
  unfold wave angle
  congr 1
  ring

private theorem neighbors (i : Fin N) (f : ℕ → ℂ) (h0 : f 0 = 0) (hN : f (N+1) = 0) :
    (∑ j : Fin N, Walk.adjacency N i j * f (j.val+1)) = f i.val + f (i.val+2) := by
  classical
  have entry (j : Fin N) : Walk.adjacency N i j * f (j.val+1) =
      (if j.val+1=i.val then f (j.val+1) else 0) +
      (if i.val+1=j.val then f (j.val+1) else 0) := by
    simp only [Walk.adjacency,SimpleGraph.adjMatrix_apply,SimpleGraph.pathGraph_adj]
    split_ifs <;> simp_all; omega
  simp_rw [entry]
  rw [Finset.sum_add_distrib]
  congr 1
  · by_cases hi : i.val=0
    · simp [hi,h0]
    · let l : Fin N := ⟨i.val-1, by have := i.isLt; omega⟩
      have eq (j : Fin N) : j.val+1=i.val ↔ j=l := by
        change _ ↔ j=⟨i.val-1,_⟩
        rw [Fin.ext_iff]; simp; omega
      simp only [eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      congr 1; dsimp [l]; omega
  · by_cases hi : i.val+1<N
    · let u : Fin N := ⟨i.val+1,hi⟩
      have eq (j : Fin N) : i.val+1=j.val ↔ j=u := by rw [Fin.ext_iff]; exact eq_comm
      simp [eq,u]
    · have endpt : i.val+2=N+1 := by have := i.isLt; omega
      have hn (j : Fin N) : ¬ i.val+1=j.val := by have := j.isLt; omega
      simp [hn,endpt,hN]

theorem adjacency_sine : Walk.adjacency N * S N = S N * Matrix.diagonal (fun r => (value r : ℂ)) := by
  ext i r
  rw [Matrix.mul_diagonal,Matrix.mul_apply]
  let f (n : ℕ) : ℂ := (Real.sin ((n:ℝ)*angle r) : ℝ)
  change (∑ j, Walk.adjacency N i j * f (j.val+1)) = _
  have hN : f (N+1) = 0 := by
    change ((Real.sin (((N+1:ℕ):ℝ)*angle r) : ℝ) : ℂ) = 0
    rw [boundary,Complex.ofReal_zero]
  rw [neighbors i f (by simp [f]) hN]
  change ((Real.sin ((i.val:ℝ)*angle r) : ℝ) : ℂ) + ((Real.sin (((i.val+2:ℕ):ℝ)*angle r) : ℝ) : ℂ)
    = ((wave i r : ℝ) : ℂ) * ((value r : ℝ) : ℂ)
  rw [← Complex.ofReal_add,← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  unfold wave value
  push_cast
  have ha : (i.val:ℝ)*angle r = ((i.val:ℝ)+1)*angle r-angle r := by ring
  have hb : ((i.val:ℝ)+2)*angle r = ((i.val:ℝ)+1)*angle r+angle r := by ring
  change Real.sin ((i.val:ℝ)*angle r) + Real.sin (((i.val:ℝ)+2)*angle r) = _
  rw [ha,hb,Real.sin_sub,Real.sin_add]
  ring

private theorem norm_sum (n : ℕ) (θ : ℝ) :
    4 * Real.sin θ * (∑ j ∈ Finset.range n, Real.sin (((j:ℝ)+1)*θ)^2) =
      2*(n:ℝ)*Real.sin θ + Real.sin θ - Real.sin ((2*(n:ℝ)+1)*θ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add,ih]
    push_cast
    let x := ((n:ℝ)+1)*θ
    have h1 : (2*(n:ℝ)+1)*θ=2*x-θ := by dsimp [x]; ring
    have h2 : (2*((n:ℝ)+1)+1)*θ=2*x+θ := by dsimp [x]; ring
    rw [h1,h2,Real.sin_sub,Real.sin_add,Real.cos_two_mul]
    change _ + 4 * Real.sin θ * Real.sin x ^ 2 = _
    nlinarith [Real.sin_sq_add_cos_sq x, congrArg (fun v : ℝ => v * Real.sin θ) (Real.sin_sq_add_cos_sq x)]

theorem wave_norm (r : Fin N) : (∑ i : Fin N, wave i r ^ 2) = ((N:ℝ)+1)/2 := by
  have h := norm_sum N (angle r)
  have endpt : (2*(N:ℝ)+1)*angle r = (2*(r.val+1) : ℕ)*Real.pi-angle r := by
    unfold angle
    push_cast
    field_simp
    <;> ring
  rw [endpt,Real.sin_nat_mul_pi_sub] at h
  simp [pow_mul] at h
  have hp := Real.sin_pos_of_pos_of_lt_pi (angle_mem r).1 (angle_mem r).2
  rw [← Fin.sum_univ_eq_sum_range] at h
  unfold wave
  push_cast
  apply (mul_left_cancel₀ (show 4*Real.sin (angle r) ≠ 0 by positivity))
  linarith

private theorem value_injective : Function.Injective (@value N) := by
  intro i j he
  have hc : Real.cos (angle i) = Real.cos (angle j) := by unfold value at he; linarith
  have ha := Real.strictAntiOn_cos.injOn
    (show angle i ∈ Set.Icc 0 Real.pi from ⟨(angle_mem i).1.le,(angle_mem i).2.le⟩)
    (show angle j ∈ Set.Icc 0 Real.pi from ⟨(angle_mem j).1.le,(angle_mem j).2.le⟩) hc
  unfold angle at ha
  apply Fin.ext
  have hp := Real.pi_pos
  field_simp at ha
  push_cast at ha
  exact_mod_cast (show (i.val:ℝ) = j.val by linarith )

private theorem diag_comm : Matrix.diagonal (fun r : Fin N => (value r : ℂ)) * (S N * S N) =
    (S N * S N) * Matrix.diagonal (fun r => (value r : ℂ)) := by
  have hs : (S N).transpose = S N := by ext i j; exact congrArg Complex.ofReal (sine_symmetric j i)
  have ha : (Walk.adjacency N).transpose = Walk.adjacency N :=
    (SimpleGraph.pathGraph N).isSymm_adjMatrix
  have h := congrArg Matrix.transpose (@adjacency_sine N)
  simp only [Matrix.transpose_mul,Matrix.diagonal_transpose,hs,ha] at h
  calc
    _ = (S N * Walk.adjacency N) * S N := by rw [← Matrix.mul_assoc,h]
    _ = _ := by rw [Matrix.mul_assoc,adjacency_sine,← Matrix.mul_assoc]

theorem sine_square : S N * S N = (((N:ℂ)+1)/2) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  ext i j
  by_cases h : i=j
  · subst j
    simp only [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one,Matrix.mul_apply,S]
    have h (k : Fin N) : (wave i k : ℂ) * (wave k i : ℂ) = ((wave k i ^ 2 : ℝ) : ℂ) := by
      rw [sine_symmetric i k,Complex.ofReal_pow,pow_two]
    simp_rw [h]
    rw [← Complex.ofReal_sum,wave_norm]
    push_cast
    rfl
  · have d := congrFun (congrFun (@diag_comm N) i) j
    simp only [Matrix.diagonal_mul,Matrix.mul_diagonal] at d
    have hn : (value i : ℂ) ≠ (value j : ℂ) := by exact_mod_cast (show value i ≠ value j from fun e => h (value_injective e))
    have hz : ((value i : ℂ) - value j) * (S N * S N) i j = 0 := by rw [sub_mul,d]; ring
    simp [Matrix.smul_apply,h,(mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hn)]

private def transform (N : ℕ) : (Matrix (Fin N) (Fin N) ℂ)ˣ where
  val := S N
  inv := (2 / ((N:ℂ)+1)) • S N
  val_inv := by rw [Matrix.mul_smul,sine_square,smul_smul]; field_simp; simp
  inv_val := by rw [Matrix.smul_mul,sine_square,smul_smul]; field_simp; simp

/-- Exact propagator for the unweighted path at every real time. -/
theorem evolution_entry (t : ℝ) (i j : Fin N) :
    Walk.evolution N t i j = (2 / ((N:ℂ)+1)) *
      ∑ r : Fin N, (wave i r : ℂ) * Complex.exp ((t:ℂ) * Complex.I * value r) * wave j r := by
  let U := transform N
  let D := Matrix.diagonal (fun r : Fin N => (value r : ℂ))
  have eq : Walk.adjacency N = (U : Matrix (Fin N) (Fin N) ℂ) * D * (↑U⁻¹ : Matrix (Fin N) (Fin N) ℂ) := by
    rw [← show Walk.adjacency N * (U : Matrix (Fin N) (Fin N) ℂ) = U.val * D from adjacency_sine]
    simp [Matrix.mul_assoc]
  unfold Walk.evolution
  rw [eq,← Matrix.smul_mul,← Matrix.mul_smul,Matrix.exp_units_conj]
  rw [← Matrix.diagonal_smul,Matrix.exp_diagonal,Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [Matrix.mul_diagonal]
  change _ * ((2 / ((N:ℂ)+1)) * (wave r j : ℂ)) = _
  rw [sine_symmetric r j]
  simp [← Complex.exp_eq_exp_ℂ,smul_eq_mul,U,transform,S]
  <;> ring

end PathUAM.Spectrum
#print axioms PathUAM.Spectrum.adjacency_sine
#print axioms PathUAM.Spectrum.wave_norm


namespace PathUAM.Spectrum
variable {N : ℕ}

private def osc (r : Fin N) (x : ℝ) := Real.sin (((r.val+1 : ℕ):ℝ)*x)

theorem angle_rev (j : Fin N) : angle j.rev = Real.pi - angle j := by
  have h : j.rev.val+j.val+1=N := by rw [Fin.val_rev]; have := j.isLt; omega
  have he : (j.rev.val:ℝ)+j.val+1=N := by exact_mod_cast h
  unfold angle; push_cast; field_simp; nlinarith [congrArg (fun x : ℝ => x*Real.pi) he]

private theorem diff_mass (i j : Fin N) :
    ∑ r : Fin N, osc r (angle i-angle j)^2 = if i=j then 0 else ((N:ℝ)+1)/2 := by
  split_ifs with hij
  · simp [hij,osc]
  let x := angle i-angle j
  have hi := angle_mem i
  have hj := angle_mem j
  have hn : Real.sin x ≠ 0 := by
    intro hz
    have h := (Real.sin_eq_zero_iff_of_lt_of_lt (by dsimp [x]; linarith : -Real.pi<x)
      (by dsimp [x]; linarith : x<Real.pi)).mp hz
    apply hij
    apply value_injective
    simp [value,sub_eq_zero.mp h]
  have endpt : (2*(N:ℝ)+1)*x = ((i.val:ℤ)-(j.val:ℤ):ℤ)*(2*Real.pi)-x := by
    dsimp [x,angle]; push_cast; field_simp; ring
  have h := norm_sum N x
  rw [endpt,Real.sin_int_mul_two_pi_sub,← Fin.sum_univ_eq_sum_range] at h
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4:ℝ)≠0) hn)
  unfold osc; push_cast
  linarith

private theorem plus_sq (r i j : Fin N) :
    osc r (angle i+angle j)^2 = osc r (angle i-angle j.rev)^2 := by
  rw [angle_rev]
  unfold osc
  have h : (((r.val+1:ℕ):ℝ))*(angle i+angle j) =
      (((r.val+1:ℕ):ℝ))*(angle i-(Real.pi-angle j)) + ((r.val+1:ℕ):ℝ)*Real.pi := by ring
  rw [h,Real.sin_add_nat_mul_pi,mul_pow,← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

private theorem product_sq (a b : ℝ) :
    4*(Real.sin a*Real.sin b)^2 = 2*(Real.sin a^2+Real.sin b^2) -
      Real.sin (a+b)^2 - Real.sin (a-b)^2 := by
  rw [Real.sin_add,Real.sin_sub]
  nlinarith [congrArg (fun x : ℝ => x * Real.sin a^2) (Real.sin_sq_add_cos_sq b),
    congrArg (fun x : ℝ => x * Real.sin b^2) (Real.sin_sq_add_cos_sq a)]

def projector (r i j : Fin N) := 2/((N:ℝ)+1) * (wave r i * wave r j)

def delta (i j : Fin N) : ℝ := if i=j then 1 else 0

theorem diagonal_ensemble (i j : Fin N) :
    (∑ r : Fin N, projector r i j ^ 2) =
      (2+delta i j+delta i j.rev)/(2*((N:ℝ)+1)) := by
  have id (r : Fin N) : 4*(wave r i*wave r j)^2 =
      2*(wave r i^2+wave r j^2)-osc r (angle i-angle j.rev)^2-osc r (angle i-angle j)^2 := by
    rw [← plus_sq]
    simpa only [wave,osc,mul_add,mul_sub] using
      product_sq (((r.val+1:ℕ):ℝ)*angle i) (((r.val+1:ℕ):ℝ)*angle j)
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun r _ => id r)
  simp only [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,wave_norm,diff_mass] at eq
  simp only [projector,mul_pow,← Finset.mul_sum,delta]
  split_ifs at * <;> field_simp at * <;> linarith

theorem projector_sum (i j : Fin N) : ∑ r, projector r i j = delta i j := by
  have h := congrArg Complex.re (congrFun (congrFun (@sine_square N) i) j)
  simp only [Matrix.mul_apply,S,Complex.re_sum,← Complex.ofReal_mul,Complex.ofReal_re] at h
  have hs (r : Fin N) : wave i r = wave r i := sine_symmetric i r
  simp_rw [hs] at h
  simp only [projector,← Finset.mul_sum]
  rw [h]
  by_cases hij : i=j <;> simp [delta,Matrix.smul_apply,hij] <;> field_simp <;> positivity

theorem wave_reflect (r j : Fin N) : wave r j.rev = (-1:ℝ)^r.val * wave r j := by
  unfold wave
  rw [angle_rev,mul_sub,Real.sin_nat_mul_pi_sub,pow_succ]
  ring

theorem signed_projector_sum (i j : Fin N) :
    ∑ r, (-1:ℝ)^r.val * projector r i j = delta i j.rev := by
  rw [← projector_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [projector,projector,wave_reflect]
  ring

end PathUAM.Spectrum
#print axioms PathUAM.Spectrum.sine_square
#print axioms PathUAM.Spectrum.evolution_entry
#print axioms PathUAM.Spectrum.diagonal_ensemble
#print axioms PathUAM.Spectrum.projector_sum
#print axioms PathUAM.Spectrum.signed_projector_sum

namespace PathUAM.Spectrum
variable {N : ℕ}

theorem mixing_expansion (t : ℝ) (i j : Fin N) :
    Walk.mixing N t i j = ∑ r, ∑ s, projector r i j * projector s i j *
      Real.cos (t*(value r-value s)) := by
  let b := fun r => projector r i j
  let a := fun r : Fin N => t*value r
  have he : Walk.evolution N t i j = ∑ r, (b r : ℂ) * Complex.exp ((a r : ℂ)*Complex.I) := by
    rw [evolution_entry,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    simp only [b,a,projector,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat,
      Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one,sine_symmetric i r,sine_symmetric j r]
    ring_nf
  have hr (r : Fin N) : ((b r : ℂ) * Complex.exp ((a r : ℂ)*Complex.I)).re =
      b r * Real.cos (a r) := by simp [Complex.mul_re,Complex.exp_ofReal_mul_I_re]
  have hi (r : Fin N) : ((b r : ℂ) * Complex.exp ((a r : ℂ)*Complex.I)).im =
      b r * Real.sin (a r) := by simp [Complex.mul_im,Complex.exp_ofReal_mul_I_im]
  rw [Walk.mixing,he,Complex.normSq_apply]
  simp only [Complex.re_sum,Complex.im_sum,hr,hi,Finset.sum_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro r _
  apply Finset.sum_congr rfl; intro s _
  rw [mul_sub,Real.cos_sub]
  dsimp [a,b]
  ring

def signMode (r : Fin N) : ℝ := (-1:ℝ)^r.val

def targetGram (r s : Fin N) : ℝ :=
  (((N:ℝ)+1)/N)*delta r s - (1+signMode r * signMode s)/(2*N)


theorem target_uniform (i j : Fin N) :
    (∑ r, ∑ s, projector r i j * projector s i j * targetGram r s) = 1/(N:ℝ) := by
  let b := fun r => projector r i j
  have term (r s : Fin N) : b r*b s*targetGram r s =
      (((N:ℝ)+1)/N)*(if s=r then b r^2 else 0) -
      (1/(2*(N:ℝ)))*(b r*b s + (signMode r*b r)*(signMode s*b s)) := by
    by_cases he : r=s <;> simp [targetGram,delta,he,Ne.symm] <;> ring
  change (∑ r, ∑ s, b r * b s * targetGram r s) = _
  simp_rw [term]
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,b,signMode,diagonal_ensemble,projector_sum,signed_projector_sum]
  have hp : (0:ℝ)<N := by exact_mod_cast (Nat.zero_le i.val |>.trans_lt i.isLt)
  unfold delta
  split_ifs <;> simp [projector_sum,signed_projector_sum, delta, *] <;> field_simp <;> ring_nf <;> grind

theorem uniform_of_gap_moments (k : ℕ) (t : Fin k → ℝ) (w : Fin k → NNReal)
    (hm : ∑ a, w a = 1)
    (hg : ∀ r s : Fin N, ∑ a, (w a : ℝ)*Real.cos (t a*(value r-value s)) = targetGram r s) :
    Walk.UniformAverageMixing N := by
  apply Walk.of_finite_readout N k t w hm
  intro i j
  rw [← target_uniform i j]
  simp_rw [mixing_expansion,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro r _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro s _
  rw [← hg,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  ring

end PathUAM.Spectrum
#print axioms PathUAM.Spectrum.mixing_expansion
#print axioms PathUAM.Spectrum.target_uniform
#print axioms PathUAM.Spectrum.uniform_of_gap_moments
