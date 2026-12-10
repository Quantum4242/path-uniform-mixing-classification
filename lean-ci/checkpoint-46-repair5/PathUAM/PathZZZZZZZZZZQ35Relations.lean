import PathUAM.PathZZZZZZQ35Lattice
import PathUAM.PathZZZZZZZZZRelationCorrection

/-! Finite, exhaustive relation inventory for q=35. The parameter bounds
are proved in Q35Lattice. The table itself is checked by kernel reduction,
not by an external numerical tolerance or an assumed lattice list. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.Q35
open OddMoments LargePrimeGap

abbrev Axes := ℤ × ℤ × ℤ × ℤ × ℤ

def fromAxes : Axes → Vec
  | (a,b,c,d,e) => lattice a b c d e

def shortAxes : List Axes := [
  (-2,-2,2,2,2),
  (-1,-1,0,1,1),
  (-1,-1,1,0,1),
  (-1,-1,1,1,0),
  (-1,-1,1,1,1),
  (-1,-1,1,1,2),
  (-1,-1,1,2,1),
  (-1,-1,2,1,1),
  (-1,0,0,0,0),
  (-1,0,0,0,1),
  (-1,0,0,1,0),
  (-1,0,0,1,1),
  (-1,0,1,0,0),
  (-1,0,1,0,1),
  (-1,0,1,1,0),
  (-1,0,1,1,1),
  (0,-1,0,0,0),
  (0,-1,0,0,1),
  (0,-1,0,1,0),
  (0,-1,0,1,1),
  (0,-1,1,0,0),
  (0,-1,1,0,1),
  (0,-1,1,1,0),
  (0,-1,1,1,1),
  (0,0,-2,0,0),
  (0,0,-1,-1,0),
  (0,0,-1,0,-1),
  (0,0,-1,0,0),
  (0,0,-1,0,1),
  (0,0,-1,1,0),
  (0,0,0,-2,0),
  (0,0,0,-1,-1),
  (0,0,0,-1,0),
  (0,0,0,-1,1),
  (0,0,0,0,-2),
  (0,0,0,0,-1),
  (0,0,0,0,0),
  (0,0,0,0,1),
  (0,0,0,0,2),
  (0,0,0,1,-1),
  (0,0,0,1,0),
  (0,0,0,1,1),
  (0,0,0,2,0),
  (0,0,1,-1,0),
  (0,0,1,0,-1),
  (0,0,1,0,0),
  (0,0,1,0,1),
  (0,0,1,1,0),
  (0,0,2,0,0),
  (0,1,-1,-1,-1),
  (0,1,-1,-1,0),
  (0,1,-1,0,-1),
  (0,1,-1,0,0),
  (0,1,0,-1,-1),
  (0,1,0,-1,0),
  (0,1,0,0,-1),
  (0,1,0,0,0),
  (1,0,-1,-1,-1),
  (1,0,-1,-1,0),
  (1,0,-1,0,-1),
  (1,0,-1,0,0),
  (1,0,0,-1,-1),
  (1,0,0,-1,0),
  (1,0,0,0,-1),
  (1,0,0,0,0),
  (1,1,-2,-1,-1),
  (1,1,-1,-2,-1),
  (1,1,-1,-1,-2),
  (1,1,-1,-1,-1),
  (1,1,-1,-1,0),
  (1,1,-1,0,-1),
  (1,1,0,-1,-1),
  (2,2,-2,-2,-2)]

def relations : Finset Vec := (shortAxes.map fromAxes).toFinset

def param (x : Fin 5) : ℤ := (x.val:ℤ)-2

private theorem bounded_param (a : ℤ) (ha : a.natAbs ≤ 2) :
    ∃ x : Fin 5, param x = a := by
  have h : -2 ≤ a ∧ a ≤ 2 := by
    by_cases hn : 0 ≤ a
    · have h' := Int.natAbs_of_nonneg hn
      omega
    · have h' := Int.ofNat_natAbs_of_nonpos (show a ≤ 0 by omega)
      omega
  let n := (a+2).toNat
  have hn : (n:ℤ) = a+2 := Int.toNat_of_nonneg (by omega)
  refine ⟨⟨n,by omega⟩,?_⟩
  change (n:ℤ)-2 = a
  omega

private def small : List (Fin 5) := [0,1,2,3,4]

private theorem mem_small (i : Fin 5) : i ∈ small := by
  fin_cases i <;> decide

private def checkAxes (a b c d e : Fin 5) : Bool :=
  if axisWeight (param a) (param b) (param c) (param d) (param e) ≤ 10 then
    decide ((param a,param b,param c,param d,param e) ∈ shortAxes)
  else true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem axes_checked :
    small.all (fun a => small.all (fun b => small.all (fun c =>
      small.all (fun d => small.all (fun e => checkAxes a b c d e))))) = true := by
  decide +kernel

private theorem axes_table : ∀ a b c d e : Fin 5,
    axisWeight (param a) (param b) (param c) (param d) (param e) ≤ 10 →
    (param a,param b,param c,param d,param e) ∈ shortAxes := by
  intro a b c d e hw
  have ha := List.all_eq_true.mp axes_checked a (mem_small a)
  have hb := List.all_eq_true.mp ha b (mem_small b)
  have hc := List.all_eq_true.mp hb c (mem_small c)
  have hd := List.all_eq_true.mp hc d (mem_small d)
  have he := List.all_eq_true.mp hd e (mem_small e)
  unfold checkAxes at he
  rw [if_pos hw] at he
  exact of_decide_eq_true he

/-- All vectors in the radius-ten relation ball, and no spurious vectors. -/
theorem relation_iff_mem (v : Vec) (h : weight v ≤ 10) :
    Phase.freq (energy 17) v = 0 ↔ v ∈ relations := by
  constructor
  · intro hz
    obtain ⟨a,b,c,d,e,ha,hb,hc,hd,he,rfl⟩ := (short_kernel v h).mp hz
    rw [weight_eq] at h
    obtain ⟨a',ha'⟩ := bounded_param a ha
    obtain ⟨b',hb'⟩ := bounded_param b hb
    obtain ⟨c',hc'⟩ := bounded_param c hc
    obtain ⟨d',hd'⟩ := bounded_param d hd
    obtain ⟨e',he'⟩ := bounded_param e he
    have ht := axes_table a' b' c' d' e'
    rw [ha',hb',hc',hd',he'] at ht
    have hm := ht h
    change lattice a b c d e ∈ (shortAxes.map fromAxes).toFinset
    apply List.mem_toFinset.mpr
    exact List.mem_map.mpr ⟨(a,b,c,d,e),hm,rfl⟩
  · intro hv
    change v ∈ (shortAxes.map fromAxes).toFinset at hv
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rcases u with ⟨a,b,c,d,e⟩
    exact (kernel _).mpr ⟨a,b,c,d,e,rfl⟩

/-- Reduction of every q=35 target coefficient to a finite exact sum of
independent-lattice coefficients. This includes the mass v=0. -/
theorem trial_sum (v : Vec) (h : weight v ≤ 2) :
    trialCoeff 17 v = ∑ c ∈ relations, freeTrialCoeff 17 (v-c) := by
  exact RelationCorrection.trial_relation_sum relations relation_iff_mem v h

end PathUAM.Q35
#print axioms PathUAM.Q35.relation_iff_mem
#print axioms PathUAM.Q35.trial_sum
