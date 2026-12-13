import PathUAM.PathEvenFiniteGap
import PathUAM.PathEvenHistogramRead

/-! Integer coefficient evaluator with the same recurrence as the
previous real-valued histogram theorem. The zero-multiplicity guard
is an exact shortcut; it does not approximate any nonzero coefficient.
All statements below are candidate Lean source. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenFiniteInteger
open EvenFourier EvenHistogramRead EvenSectorFourier

abbrev IHist := ℕ → ℤ

def asReal (h : IHist) : Hist := fun k => (h k:ℝ)
def iIndicator (k l : ℕ) : ℤ := if k=l then 1 else 0
def iTransfer (h : IHist) (k l : ℕ) : IHist :=
  fun j => h j-iIndicator k j+iIndicator l j
def iCounts {n : ℕ} (v : Vec n) : IHist :=
  fun k => ∑ i : Fin n,iIndicator (v i).natAbs k

theorem cast_transfer (h : IHist) (k l : ℕ) :
    asReal (iTransfer h k l)=transfer (asReal h) k l := by
  funext j
  simp [asReal,iTransfer,transfer,iIndicator,indicator,Int.cast_add,Int.cast_sub]
  split <;> split <;> norm_num

theorem cast_counts {n : ℕ} (v : Vec n) : asReal (iCounts v)=counts v := by
  funext k
  simp only [asReal,iCounts,counts,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : (v i).natAbs=k <;> simp [iIndicator,indicator,h]

def iOffset (b d : Bool) : ℤ := if !d && b then 1 else 0
theorem cast_offset (b d : Bool) : (iOffset b d:ℝ)=2*offset b d := by
  cases b <;> cases d <;> norm_num [iOffset,offset,EvenBudget.bias]

def iScaledRead (n : ℕ) (b : Bool) : List Bool → ℕ → IHist → ℤ
  | [],_,h => if h 0=(n:ℤ) then 1 else 0
  | d::ds,K,h =>
    (if iOffset b d=0 then 0 else iOffset b d*iScaledRead n b ds (K+degree d) h) +
    ∑ k∈Finset.range (K+1),
      (if h k=0 then 0 else h k*
        (iScaledRead n b ds (K+degree d) (iTransfer h k (k+degree d))+
         iScaledRead n b ds (K+degree d) (iTransfer h k (lower k (degree d)))))

theorem scaledRead_cast (n : ℕ) (b : Bool) (ds : List Bool) (K : ℕ) (h : IHist) :
    (iScaledRead n b ds K h:ℝ)=scaledRead n b ds K (asReal h) := by
  induction ds generalizing K h with
  | nil =>
    by_cases hz : h 0=(n:ℤ)
    · have he : asReal h 0=(n:ℝ) := by exact_mod_cast hz
      simp [iScaledRead,scaledRead,hz,he]
    · have he : asReal h 0≠(n:ℝ) := by exact_mod_cast hz
      simp [iScaledRead,scaledRead,hz,he]
  | cons d ds ih =>
    simp only [iScaledRead,scaledRead,Int.cast_add,Int.cast_sum]
    congr 1
    · by_cases hz : iOffset b d=0
      · have he := cast_offset b d
        rw [hz,Int.cast_zero] at he
        simp [hz,← he]
      · rw [if_neg hz,Int.cast_mul,cast_offset,ih]
    · apply Finset.sum_congr rfl
      intro k _
      by_cases hz : h k=0
      · simp [hz,asReal]
      · rw [if_neg hz,Int.cast_mul,Int.cast_add,ih,ih,cast_transfer,cast_transfer]
        rfl

def iAmplitude (n : ℕ) : Fin 4 → ℤ :=
  ![20000*(n:ℤ)^2,-3707*(n:ℤ),127,-1336*(n:ℤ)]

theorem cast_amplitude (n : ℕ) (i : Fin 4) :
    (iAmplitude n i:ℝ)=intAmplitude n i := by
  fin_cases i <;> norm_num [iAmplitude,intAmplitude,Matrix.cons_val_zero,Matrix.cons_val_succ]

def iNumerator (n : ℕ) (b : Bool) (K : ℕ) (h : IHist) : ℤ :=
  ∑ i : Fin 4,∑ j : Fin 4,iAmplitude n i*iAmplitude n j*
    iScaledRead n b (termWord i++termWord j) K h

theorem numerator_cast (n : ℕ) (b : Bool) (K : ℕ) (h : IHist) :
    (iNumerator n b K h:ℝ)=numerator n b K (asReal h) := by
  simp only [iNumerator,numerator,Int.cast_sum,Int.cast_mul,cast_amplitude,scaledRead_cast]

def bound {n : ℕ} (v : Vec n) : ℕ := Finset.univ.sup (fun i => (v i).natAbs)
def scaledCoeff {n : ℕ} (b : Bool) (v : Vec n) : ℤ :=
  iNumerator n b (bound v) (iCounts v)

theorem scaledCoeff_exact {n : ℕ} (b : Bool) (v : Vec n) (hn : 0<n) :
    (scaledCoeff b v:ℝ)=EvenBudget.den (n:ℝ)*trialRead b freeHit v := by
  unfold scaledCoeff
  rw [numerator_cast,cast_counts]
  exact numerator_exact b v (bound v) hn (fun i => Finset.le_sup (Finset.mem_univ i))

def scaledMoment {n : ℕ} (b : Bool) (R : Finset (Vec n)) (v : Vec n) : ℤ :=
  ∑ c∈R,scaledCoeff b (v-c)

theorem scaledMoment_exact {n : ℕ} (b : Bool) (R : Finset (Vec n))
    (v : Vec n) (hn : 0<n) :
    (scaledMoment b R v:ℝ)=EvenBudget.den (n:ℝ)*finiteRead b R v := by
  simp only [scaledMoment,finiteRead,Int.cast_sum,scaledCoeff_exact b _ hn,Finset.mul_sum]

def targetInteger {n : ℕ} (b : Bool) (u : ℤ) : EvenCorrection.Mark n → ℤ
  | .inr (.inl _) => if b then u else 0
  | _ => u

def scaledGap {n : ℕ} (b : Bool) (N u : ℤ) (R : Finset (Vec n)) : ℤ :=
  -N*u-scaledMoment b R 0-
    2*∑ x : EvenCorrection.Mark n, |targetInteger b u x-scaledMoment b R (EvenMarks.code x)|

/-- A positive integer certificate implies the actual exact real gap.
The integer u is the existing normalized independent pair coefficient,
not a separately chosen target. -/
theorem scaledGap_positive {n : ℕ} (b : Bool) (N u : ℤ) (R : Finset (Vec n))
    (hn : 0<n) (hN : N≠0)
    (hu : (u:ℝ)=EvenBudget.den (n:ℝ)*EvenBudget.U b n)
    (hg : 0<scaledGap b N u R) :
    0<finiteGap b (N:ℝ) R := by
  let den := EvenBudget.den (n:ℝ)
  have hd : 0<den := by unfold den EvenBudget.den; positivity
  have hNR : (N:ℝ)≠0 := by exact_mod_cast hN
  have hT : (-(N:ℝ)*(u:ℝ))=den*EvenCorrection.normalizer b n (N:ℝ) := by
    rw [hu]
    unfold EvenCorrection.normalizer den
    ring
  have ht (x : EvenCorrection.Mark n) :
      (targetInteger b u x:ℝ)=den*(EvenCorrection.normalizer b n (N:ℝ)*
        EvenCorrection.target b n (N:ℝ) x) := by
    rw [EvenCorrection.scaled_target b n _ hNR]
    rcases x with i|j
    · simp [targetInteger,hu,den]
    · rcases j with i|p
      · cases b <;> simp [targetInteger,EvenBudget.bias,hu,den]
      · simp [targetInteger,hu,den]
  have he (x : EvenCorrection.Mark n) :
      ((|targetInteger b u x-scaledMoment b R (EvenMarks.code x)|:ℤ):ℝ)=
        den*|EvenCorrection.normalizer b n (N:ℝ)*EvenCorrection.target b n (N:ℝ) x-
          finiteRead b R (EvenMarks.code x)| := by
    rw [Int.cast_abs,Int.cast_sub,ht,scaledMoment_exact b R _ hn]
    change |den*(EvenCorrection.normalizer b n (N:ℝ)*EvenCorrection.target b n (N:ℝ) x) -
      den*finiteRead b R (EvenMarks.code x)| = _
    rw [← mul_sub,abs_mul,abs_of_pos hd]
  have hcast : (scaledGap b N u R:ℝ)=den*finiteGap b (N:ℝ) R := by
    unfold scaledGap finiteGap
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_ofNat,Int.cast_sum]
    rw [hT,scaledMoment_exact b R 0 hn]
    simp_rw [he,← Finset.mul_sum]
    dsimp [den]
    ring
  have hp : (0:ℝ)<(scaledGap b N u R:ℝ) := by exact_mod_cast hg
  rw [hcast] at hp
  exact pos_of_mul_pos_left hp hd.le

end PathUAM.EvenFiniteInteger
#print axioms PathUAM.EvenFiniteInteger.cast_transfer
#print axioms PathUAM.EvenFiniteInteger.cast_counts
#print axioms PathUAM.EvenFiniteInteger.cast_offset
#print axioms PathUAM.EvenFiniteInteger.scaledRead_cast
#print axioms PathUAM.EvenFiniteInteger.cast_amplitude
#print axioms PathUAM.EvenFiniteInteger.numerator_cast
#print axioms PathUAM.EvenFiniteInteger.scaledCoeff_exact
#print axioms PathUAM.EvenFiniteInteger.scaledMoment_exact
#print axioms PathUAM.EvenFiniteInteger.scaledGap_positive
