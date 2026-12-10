import PathUAM.PathZZZZZSpectrumReadout
import PathUAM.PathResidueCoordinates
import Mathlib.LinearAlgebra.Matrix.Notation

/-! The exact q=35 spectral lattice, with a small bounded parameter box
for every relation used by the degree-four Fourier polynomial. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.Q35
open OddMoments
abbrev Vec := Fin 17 → ℤ

def rootArray (v : Vec) : Fin 35 → ℤ :=
  ![0, v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13, v 14, v 15, v 16, v 16, v 15, v 14, v 13, v 12, v 11, v 10, v 9, v 8, v 7, v 6, v 5, v 4, v 3, v 2, v 1, v 0]

def row (v : Vec) : Fin 5 → Fin 7 → ℤ :=
  ![![0, v 4, v 9, v 14, v 14, v 9, v 4],
    ![v 6, v 11, v 16, v 12, v 7, v 2, v 1],
    ![v 13, v 15, v 10, v 5, v 0, v 3, v 8],
    ![v 13, v 8, v 3, v 0, v 5, v 10, v 15],
    ![v 6, v 1, v 2, v 7, v 12, v 16, v 11]]

def lattice (a b c d e : ℤ) : Vec := ![b+e, a+c, a+d, b+d, c, b+e, a, a+e, b+c, d, b+d, a+c, a+e, b, e, b+c, a+d]

private theorem row_index (v : Vec) (i : Fin 5) (j : Fin 7) :
    rootArray v (ResidueCoordinates.index 5 7 (i,j)) = row v i j := by
  fin_cases i <;> fin_cases j <;> rfl

set_option maxHeartbeats 4000000 in
theorem kernel (v : Vec) : Phase.freq (energy 17) v = 0 ↔
    ∃ a b c d e : ℤ, v = lattice a b c d e := by
  let w := Complex.exp (2*Real.pi*Complex.I/35)
  have hw : IsPrimitiveRoot w (5*7) := Complex.isPrimitiveRoot_exp _ (by decide)
  have conv : ((Phase.freq (energy 17) v : ℝ) : ℂ) =
      ∑ t : Fin (5*7), (rootArray v t : ℂ)*w^t.val := by
    simp only [Phase.freq,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast,paired_energy]
    change (∑ i : Fin 17, (v i : ℂ)*(w^(i.val+1)+w^(35-(i.val+1)))) = _
    norm_num [Fin.sum_univ_succ,rootArray,Fin.succ] <;> ring
  rw [← Complex.ofReal_eq_zero,conv,
    ResidueCoordinates.cyclic_kernel_iff 5 7 (by decide) (by decide) (by decide) hw]
  simp only [row_index]
  constructor
  · rintro ⟨a,b,h⟩
    have h0 : a 0 + b 0 = 0 := (h 0 0).symm
    have rect (i : Fin 5) (j : Fin 7) : row v i j = row v i 0 + row v 0 j := by
      rw [h i j,h i 0,h 0 j]
      omega
    refine ⟨v 6,v 13,v 4,v 9,v 14,funext fun i => ?_⟩
    fin_cases i
    · exact rect 3 3
    · exact rect 1 6
    · exact rect 4 2
    · exact rect 2 5
    · rfl
    · exact rect 3 4
    · rfl
    · exact rect 4 3
    · exact rect 2 6
    · rfl
    · exact rect 3 5
    · exact rect 1 1
    · exact rect 4 4
    · rfl
    · rfl
    · exact rect 3 6
    · exact rect 1 2
  · rintro ⟨a,b,c,d,e,rfl⟩
    refine ⟨![0,a,b,b,a],![0,c,d,e,e,d,c],?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [row,lattice]

/-- The exact radius of an additive symmetric 5×7 root array. -/
def axisWeight (a b c d e : ℤ) : ℕ :=
  a.natAbs + b.natAbs + c.natAbs + d.natAbs + e.natAbs +
    2*((a+c).natAbs+(a+d).natAbs+(a+e).natAbs+
      (b+c).natAbs+(b+d).natAbs+(b+e).natAbs)

theorem weight_eq (a b c d e : ℤ) : weight (lattice a b c d e) =
    axisWeight a b c d e := by
  norm_num [weight,lattice,axisWeight,Fin.sum_univ_succ,Fin.succ] <;> omega

private theorem mag_triangle (a c : ℤ) : a.natAbs ≤ c.natAbs + (a+c).natAbs := by
  have h := Int.natAbs_sub_le (a+c) c
  have h' : ((a+c)-c).natAbs = a.natAbs := by simp
  rw [h'] at h
  omega

/-- A 20-root support budget implies that every axis lies in [-2,2].
The inequalities here avoid any enumeration of unbounded integer tuples. -/
theorem axis_bounds (a b c d e : ℤ) (h : axisWeight a b c d e ≤ 10) :
    a.natAbs ≤ 2 ∧ b.natAbs ≤ 2 ∧ c.natAbs ≤ 2 ∧ d.natAbs ≤ 2 ∧ e.natAbs ≤ 2 := by
  have hac := mag_triangle a c
  have had := mag_triangle a d
  have hae := mag_triangle a e
  have hbc := mag_triangle b c
  have hbd := mag_triangle b d
  have hbe := mag_triangle b e
  have hca : c.natAbs ≤ a.natAbs + (a+c).natAbs := by simpa [add_comm] using mag_triangle c a
  have hcb : c.natAbs ≤ b.natAbs + (b+c).natAbs := by simpa [add_comm] using mag_triangle c b
  have hda : d.natAbs ≤ a.natAbs + (a+d).natAbs := by simpa [add_comm] using mag_triangle d a
  have hdb : d.natAbs ≤ b.natAbs + (b+d).natAbs := by simpa [add_comm] using mag_triangle d b
  have hea : e.natAbs ≤ a.natAbs + (a+e).natAbs := by simpa [add_comm] using mag_triangle e a
  have heb : e.natAbs ≤ b.natAbs + (b+e).natAbs := by simpa [add_comm] using mag_triangle e b
  unfold axisWeight at h
  have ha : a.natAbs ≤ 2 := by omega
  have hb : b.natAbs ≤ 2 := by omega
  exact ⟨ha,hb,by omega,by omega,by omega⟩

def charge (v : Vec) : ℤ := ∑ i, v i

theorem charge_eq (a b c d e : ℤ) : charge (lattice a b c d e) =
    7*(a+b)+5*(c+d+e) := by
  norm_num [charge,lattice,Fin.sum_univ_succ,Fin.succ] <;> ring

/-- A decidable bounded parameterization of the whole short relation ball.
No claim about relations outside the ten-unit ball is needed here. -/
theorem short_kernel (v : Vec) (h : weight v ≤ 10) :
    Phase.freq (energy 17) v = 0 ↔
      ∃ a b c d e : ℤ,
        a.natAbs ≤ 2 ∧ b.natAbs ≤ 2 ∧ c.natAbs ≤ 2 ∧ d.natAbs ≤ 2 ∧ e.natAbs ≤ 2 ∧
        v = lattice a b c d e := by
  constructor
  · intro hz
    obtain ⟨a,b,c,d,e,rfl⟩ := (kernel v).mp hz
    rw [weight_eq] at h
    obtain ⟨ha,hb,hc,hd,he⟩ := axis_bounds a b c d e h
    exact ⟨a,b,c,d,e,ha,hb,hc,hd,he,rfl⟩
  · rintro ⟨a,b,c,d,e,_,_,_,_,_,rfl⟩
    exact (kernel _).mpr ⟨a,b,c,d,e,rfl⟩

end PathUAM.Q35
#print axioms PathUAM.Q35.kernel
#print axioms PathUAM.Q35.weight_eq
#print axioms PathUAM.Q35.axis_bounds
#print axioms PathUAM.Q35.charge_eq
#print axioms PathUAM.Q35.short_kernel
