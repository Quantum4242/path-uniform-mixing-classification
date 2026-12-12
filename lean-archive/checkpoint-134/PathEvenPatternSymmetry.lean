import PathUAM.PathEvenSignedCost

/-! DP III §5. Independent-circle Fourier coefficients are invariant under
signed coordinate permutations. The full radius-two cost is invariant too.
Identifying the signed mark family with the radius-two ball is a separate
coverage obligation. No assertion about actual lattice multiplicities is made. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenPatternSymmetry
open EvenFourier
variable {n : ℕ}

def sign (b : Bool) : ℤ := if b then -1 else 1

def move (e : Equiv.Perm (Fin n)) (s : Fin n → Bool) (v : Vec n) : Vec n :=
  fun i => sign (s i)*v (e i)

theorem move_add (e : Equiv.Perm (Fin n)) (s : Fin n → Bool) (u v : Vec n) :
    move e s (u+v)=move e s u+move e s v := by
  funext i
  simp [move,Pi.add_apply,mul_add]

theorem move_sub (e : Equiv.Perm (Fin n)) (s : Fin n → Bool) (u v : Vec n) :
    move e s (u-v)=move e s u-move e s v := by
  funext i
  simp [move,Pi.sub_apply,mul_sub]

def moveEquiv (e : Equiv.Perm (Fin n)) (s : Fin n → Bool) : Vec n ≃ Vec n where
  toFun := move e s
  invFun := move e.symm (fun i => s (e.symm i))
  left_inv v := by
    funext i
    cases hs : s (e.symm i) <;> simp [move,sign,hs]
  right_inv v := by
    funext i
    cases hs : s i <;> simp [move,sign,hs]

theorem move_zero_iff (e : Equiv.Perm (Fin n)) (s : Fin n → Bool) (v : Vec n) :
    move e s v=0 ↔ v=0 := by
  have hzero : move e s (0 : Vec n)=0 := by funext i; simp [move]
  constructor
  · intro h
    apply (moveEquiv e s).injective
    change move e s v=move e s 0
    exact h.trans hzero.symm
  · rintro rfl; exact hzero

theorem move_weight (e : Equiv.Perm (Fin n)) (s : Fin n → Bool) (v : Vec n) :
    OddMoments.weight (move e s v)=OddMoments.weight v := by
  unfold OddMoments.weight
  calc
    (∑ i : Fin n, (move e s v i).natAbs) = ∑ i : Fin n, (v (e i)).natAbs := by
      apply Finset.sum_congr rfl
      intro i _
      cases hs : s i <;> simp [move,sign,hs]
    _ = _ := e.sum_comp (fun i => (v i).natAbs)

theorem move_shift (e : Equiv.Perm (Fin n)) (s : Fin n → Bool) (d : Bool) (j : Fin n) :
    move e s (shift d (e j)) = if s j then -shift d j else shift d j := by
  funext i
  by_cases h : i=j
  · subst i
    cases hd : d <;> cases hs : s j <;>
      simp [move,sign,shift,OddMoments.unit,hd,hs,Pi.add_apply,Pi.neg_apply]
  · have he : e i≠e j := fun hh => h (e.injective hh)
    cases hd : d <;> cases hs : s j <;>
      simp [move,sign,shift,OddMoments.unit,hd,hs,Pi.add_apply,Pi.neg_apply,h,he]

theorem read_move (e : Equiv.Perm (Fin n)) (s : Fin n → Bool) (b : Bool)
    (ds : List Bool) (v : Vec n) : read b freeHit ds (move e s v)=read b freeHit ds v := by
  induction ds generalizing v with
  | nil => simp [read,freeHit,move_zero_iff]
  | cons d ds ih =>
    simp only [read,ih v]
    congr 1
    rw [← e.sum_comp (fun i : Fin n => (1/2:ℝ)*
      (read b freeHit ds (v+shift d i)+read b freeHit ds (v-shift d i)))]
    apply Finset.sum_congr rfl
    intro j _
    have hp := ih (v+shift d (e j))
    have hm := ih (v-shift d (e j))
    rw [move_add,move_shift] at hp
    rw [move_sub,move_shift] at hm
    cases hs : s j
    · simp [hs] at hp hm
      rw [hp,hm]
    · have hp' : read b freeHit ds (move e s v-shift d j)=
          read b freeHit ds (v+shift d (e j)) := by
        simpa [hs,sub_eq_add_neg] using hp
      have hm' : read b freeHit ds (move e s v+shift d j)=
          read b freeHit ds (v-shift d (e j)) := by simpa [hs] using hm
      rw [hp',hm']
      ring

theorem trialRead_move (e : Equiv.Perm (Fin n)) (s : Fin n → Bool) (b : Bool) (v : Vec n) :
    trialRead b freeHit (move e s v)=trialRead b freeHit v := by
  simp only [trialRead,read_move e s b]

-- Finite radius ball without a frequency constraint. This is the set of
-- all integer shifts used in the paper's full signed error cost.
def radiusBall (n B : ℕ) : Finset (Vec n) := by
  classical
  exact (Finset.univ.image (fun f : Fin n → Fin (2*B+1) =>
    fun i => ((f i).val : ℤ)-(B:ℤ))).filter (fun v => OddMoments.weight v≤B)

theorem mem_radiusBall (B : ℕ) (v : Vec n) :
    v∈radiusBall n B ↔ OddMoments.weight v≤B := by
  classical
  unfold radiusBall
  rw [Finset.mem_filter]
  constructor
  · intro h; exact h.2
  · intro hw
    have hb (i : Fin n) : (v i).natAbs≤B := by
      have h := Finset.single_le_sum (f:=fun j : Fin n => (v j).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      exact h.trans hw
    have hr (i : Fin n) : -(B:ℤ)≤v i ∧ v i≤(B:ℤ) := by
      have h := hb i
      by_cases hs : 0≤v i
      · have he := Int.natAbs_of_nonneg hs; omega
      · have he := Int.ofNat_natAbs_of_nonpos (show v i≤0 by omega); omega
    let f (i : Fin n) : Fin (2*B+1) := ⟨(v i+(B:ℤ)).toNat,by have h := hr i; omega⟩
    refine ⟨Finset.mem_image.mpr ⟨f,Finset.mem_univ _,?_⟩,hw⟩
    funext i
    have h := hr i
    change ((v i+(B:ℤ)).toNat:ℤ)-(B:ℤ)=v i
    rw [Int.toNat_of_nonneg (by omega)]
    omega

theorem map_radiusBall (e : Equiv.Perm (Fin n)) (s : Fin n → Bool) (B : ℕ) :
    (radiusBall n B).map (moveEquiv e s).toEmbedding=radiusBall n B := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hx
    rw [mem_radiusBall] at hv ⊢
    change OddMoments.weight (move e s v)≤B
    rwa [move_weight]
  · intro hx
    refine Finset.mem_map.mpr ⟨(moveEquiv e s).symm x,?_,?_⟩
    · rw [mem_radiusBall] at hx ⊢
      have h := move_weight e s ((moveEquiv e s).symm x)
      change OddMoments.weight (moveEquiv e s ((moveEquiv e s).symm x)) = _ at h
      rw [Equiv.apply_symm_apply] at h
      rw [← h]; exact hx
    · exact (moveEquiv e s).apply_symm_apply x

def ballCost (b : Bool) (c : Vec n) : ℝ :=
  ∑ v∈radiusBall n 2, |trialRead b freeHit (v-c)|

theorem ballCost_move (e : Equiv.Perm (Fin n)) (s : Fin n → Bool) (b : Bool) (c : Vec n) :
    ballCost b (move e s c)=ballCost b c := by
  calc
    ballCost b (move e s c) = ∑ v∈radiusBall n 2,
        |trialRead b freeHit (move e s v-move e s c)| := by
      unfold ballCost
      conv_lhs => rw [← map_radiusBall e s 2,Finset.sum_map]
      rfl
    _ = ballCost b c := by
      unfold ballCost
      apply Finset.sum_congr rfl
      intro v _
      rw [← move_sub,trialRead_move]

end PathUAM.EvenPatternSymmetry
#print axioms PathUAM.EvenPatternSymmetry.move_add
#print axioms PathUAM.EvenPatternSymmetry.move_sub
#print axioms PathUAM.EvenPatternSymmetry.move_zero_iff
#print axioms PathUAM.EvenPatternSymmetry.move_weight
#print axioms PathUAM.EvenPatternSymmetry.move_shift
#print axioms PathUAM.EvenPatternSymmetry.read_move
#print axioms PathUAM.EvenPatternSymmetry.trialRead_move
#print axioms PathUAM.EvenPatternSymmetry.mem_radiusBall
#print axioms PathUAM.EvenPatternSymmetry.map_radiusBall
#print axioms PathUAM.EvenPatternSymmetry.ballCost_move
