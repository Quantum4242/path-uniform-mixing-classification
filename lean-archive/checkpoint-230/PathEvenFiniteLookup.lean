import PathUAM.PathEvenFiniteInteger

/-! DP III §6. Check the distinct small histogram coefficients once, then
reuse them in every signed moment. Coefficient lookup is conditional on
a finite coverage/equality certificate, not an untrusted oracle. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenFiniteInteger
open EvenFourier EvenHistogramRead EvenSectorFourier
variable {n : ℕ}

theorem weight_add_le (u v : Vec n) :
    OddMoments.weight (u+v)≤OddMoments.weight u+OddMoments.weight v := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => Int.natAbs_add_le (u i) (v i))
  rw [Finset.sum_add_distrib] at h
  exact h

theorem weight_sub_le (u v : Vec n) :
    OddMoments.weight (u-v)≤OddMoments.weight u+OddMoments.weight v := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => Int.natAbs_sub_le (u i) (v i))
  rw [Finset.sum_add_distrib] at h
  exact h

theorem weight_neg_eq (v : Vec n) : OddMoments.weight (-v)=OddMoments.weight v := by
  simp [OddMoments.weight]

theorem read_outside (b : Bool) (ds : List Bool) (v : Vec n)
    (hw : wordDegree ds<OddMoments.weight v) : read b freeHit ds v=0 := by
  induction ds generalizing v with
  | nil =>
    have hv : v≠0 := by
      intro h; subst v; simp [wordDegree,OddMoments.weight] at hw
    simp [read,freeHit,hv]
  | cons d ds ih =>
    change degree d+wordDegree ds<OddMoments.weight v at hw
    have h0 := ih v (by omega)
    have hp (i : Fin n) : read b freeHit ds (v+shift d i)=0 := by
      apply ih
      have h := weight_sub_le (v+shift d i) (shift d i)
      rw [show v+shift d i-shift d i=v by abel] at h
      have hs := shift_weight d i
      omega
    have hm (i : Fin n) : read b freeHit ds (v-shift d i)=0 := by
      apply ih
      have h := weight_add_le (v-shift d i) (shift d i)
      rw [show v-shift d i+shift d i=v by abel] at h
      have hs := shift_weight d i
      omega
    simp [read,h0,hp,hm]

theorem scaledCoeff_outside (b : Bool) (v : Vec n) (hn : 0<n)
    (hw : 8<OddMoments.weight v) : scaledCoeff b v=0 := by
  have h : trialRead b freeHit v=0 := by
    unfold trialRead
    have hz (i j : Fin 4) : read b freeHit (termWord i++termWord j) v=0 :=
      read_outside b _ v ((term_pair_degree i j).trans_lt hw)
    simp [hz]
  have he := scaledCoeff_exact b v hn
  rw [h,mul_zero] at he
  exact_mod_cast he

theorem coordinate_le_weight (v : Vec n) (i : Fin n) :
    (v i).natAbs≤OddMoments.weight v := by
  unfold OddMoments.weight
  exact Finset.single_le_sum (f:=fun j => (v j).natAbs) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)

abbrev Key := Fin 9 → ℤ
def key (v : Vec n) : Key := fun i => iCounts v i.val
def liftKey (k : Key) : IHist := fun j => if h : j<9 then k ⟨j,h⟩ else 0

theorem liftKey_exact (v : Vec n) (hw : OddMoments.weight v≤8) :
    liftKey (key v)=iCounts v := by
  funext j
  unfold liftKey
  split
  · rfl
  · symm
    unfold iCounts
    apply Finset.sum_eq_zero
    intro i _
    have hi := coordinate_le_weight v i
    simp [iIndicator,show (v i).natAbs≠j by omega]

theorem scaledCoeff_key (b : Bool) (v : Vec n) (hn : 0<n)
    (hw : OddMoments.weight v≤8) :
    scaledCoeff b v=iNumerator n b 8 (liftKey (key v)) := by
  have he := scaledCoeff_exact b v hn
  have hf := numerator_cast n b 8 (liftKey (key v))
  rw [liftKey_exact v hw,cast_counts] at hf
  rw [numerator_exact b v 8 hn (fun i => (coordinate_le_weight v i).trans hw)] at hf
  exact_mod_cast he.trans hf.symm

def markVectors (n : ℕ) : Finset (Vec n) :=
  insert 0 (Finset.univ.image (fun x : EvenCorrection.Mark n => EvenMarks.code x))

def usedKeys (R : Finset (Vec n)) : Finset Key :=
  ((markVectors n ×ˢ R).filter (fun p => OddMoments.weight (p.1-p.2)≤8)).image
    (fun p => key (p.1-p.2))

/-- A finite certificate checks every used histogram, not every
individual mark-relation pair. -/
def TableValid (b : Bool) (R : Finset (Vec n)) (lookup : Key → ℤ) : Prop :=
  ∀ k∈usedKeys R,lookup k=iNumerator n b 8 (liftKey k)

def fastCoeff (lookup : Key → ℤ) (v : Vec n) : ℤ :=
  if OddMoments.weight v≤8 then lookup (key v) else 0

theorem fastCoeff_exact (b : Bool) (R : Finset (Vec n)) (lookup : Key → ℤ)
    (hn : 0<n) (hvalid : TableValid b R lookup)
    (v c : Vec n) (hv : v∈markVectors n) (hc : c∈R) :
    fastCoeff lookup (v-c)=scaledCoeff b (v-c) := by
  by_cases hw : OddMoments.weight (v-c)≤8
  · have hk : key (v-c)∈usedKeys R := by
      apply Finset.mem_image.mpr
      refine ⟨(v,c),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv,hc⟩,hw⟩,rfl⟩
    rw [fastCoeff,if_pos hw,hvalid _ hk,scaledCoeff_key b _ hn hw]
  · rw [fastCoeff,if_neg hw,scaledCoeff_outside b _ hn (by omega)]

def fastMoment (R : Finset (Vec n)) (lookup : Key → ℤ) (v : Vec n) : ℤ :=
  ∑ c∈R,fastCoeff lookup (v-c)

theorem fastMoment_exact (b : Bool) (R : Finset (Vec n)) (lookup : Key → ℤ)
    (hn : 0<n) (hvalid : TableValid b R lookup)
    (v : Vec n) (hv : v∈markVectors n) :
    fastMoment R lookup v=scaledMoment b R v := by
  apply Finset.sum_congr rfl
  intro c hc
  exact fastCoeff_exact b R lookup hn hvalid v c hv hc

def fastGap (b : Bool) (N u : ℤ) (R : Finset (Vec n)) (lookup : Key → ℤ) : ℤ :=
  -N*u-fastMoment R lookup 0-
    2*(∑ x : EvenCorrection.Mark n, |targetInteger b u x-fastMoment R lookup (EvenMarks.code x)|)

theorem fastGap_exact (b : Bool) (N u : ℤ) (R : Finset (Vec n)) (lookup : Key → ℤ)
    (hn : 0<n) (hvalid : TableValid b R lookup) :
    fastGap b N u R lookup=scaledGap b N u R := by
  have hz := fastMoment_exact b R lookup hn hvalid 0 (by simp [markVectors])
  have hx (x : EvenCorrection.Mark n) := fastMoment_exact b R lookup hn hvalid
    (EvenMarks.code x) (by
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)
  unfold fastGap scaledGap
  simp_rw [hz,hx]

theorem finiteGap_of_table (b : Bool) (N u : ℤ) (R : Finset (Vec n)) (lookup : Key → ℤ)
    (hn : 0<n) (hN : N≠0)
    (hu : (u:ℝ)=EvenBudget.den (n:ℝ)*EvenBudget.U b n)
    (hvalid : TableValid b R lookup)
    (hg : 0<fastGap b N u R lookup) :
    0<finiteGap b (N:ℝ) R := by
  apply scaledGap_positive b N u R hn hN hu
  rwa [← fastGap_exact b N u R lookup hn hvalid]

end PathUAM.EvenFiniteInteger
#print axioms PathUAM.EvenFiniteInteger.weight_add_le
#print axioms PathUAM.EvenFiniteInteger.weight_sub_le
#print axioms PathUAM.EvenFiniteInteger.weight_neg_eq
#print axioms PathUAM.EvenFiniteInteger.read_outside
#print axioms PathUAM.EvenFiniteInteger.scaledCoeff_outside
#print axioms PathUAM.EvenFiniteInteger.coordinate_le_weight
#print axioms PathUAM.EvenFiniteInteger.liftKey_exact
#print axioms PathUAM.EvenFiniteInteger.scaledCoeff_key
#print axioms PathUAM.EvenFiniteInteger.fastCoeff_exact
#print axioms PathUAM.EvenFiniteInteger.fastMoment_exact
#print axioms PathUAM.EvenFiniteInteger.fastGap_exact
#print axioms PathUAM.EvenFiniteInteger.finiteGap_of_table
