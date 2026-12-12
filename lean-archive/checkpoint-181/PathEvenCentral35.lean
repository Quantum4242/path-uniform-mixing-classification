import PathUAM.PathEvenLargeSymTransport
import PathUAM.PathZZZZZZZZZZQ35Relations

/-! DP III §4.4: the symmetric central 35 catalogue.
Reuse Q35's certified radius-ten weight bounds and exact short-axis list.
The physical coefficient signs are irrelevant to the even density cost. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenCentral35

abbrev Axis := Q35.Axes
def mixed (x : Axis) : Prop :=
  (x.1 ≠ 0 ∨ x.2.1 ≠ 0) ∧
  (x.2.2.1 ≠ 0 ∨ x.2.2.2.1 ≠ 0 ∨ x.2.2.2.2 ≠ 0)

def symCatalog : Finset Axis := Q35.shortAxes.toFinset.filter mixed

def symVec (x : Axis) : Fin 17 → ℤ := Q35.fromAxes x

def occupied (v : Fin 17 → ℤ) : ℕ :=
  (Finset.univ.filter (fun i => v i≠0)).card

def signature (v : Fin 17 → ℤ) : ℕ × ℕ := (OddMoments.weight v,occupied v)

def symClass (w k : ℕ) : Finset Axis :=
  symCatalog.filter (fun x => signature (symVec x)=(w,k))

theorem sym_catalog_card : symCatalog.card=44 := by decide +kernel

theorem sym_counts :
    (symClass 5 5).card=2 ∧ (symClass 10 5).card=2 ∧
    (symClass 8 8).card=18 ∧ (symClass 9 9).card=12 ∧
    (symClass 10 10).card=4 ∧ (symClass 10 9).card=6 := by
  decide +kernel

theorem sym_cover (x : Axis) (hx : x∈symCatalog) :
    signature (symVec x)=(5,5) ∨ signature (symVec x)=(10,5) ∨
    signature (symVec x)=(8,8) ∨ signature (symVec x)=(9,9) ∨
    signature (symVec x)=(10,10) ∨ signature (symVec x)=(10,9) := by
  have H : ∀ x∈symCatalog,
      signature (symVec x)=(5,5) ∨ signature (symVec x)=(10,5) ∨
      signature (symVec x)=(8,8) ∨ signature (symVec x)=(9,9) ∨
      signature (symVec x)=(10,10) ∨ signature (symVec x)=(10,9) := by decide +kernel
  exact H x hx

theorem sym_coeff_bound (x : Axis) (hx : x∈symCatalog) :
    ∀ i, (symVec x i).natAbs≤2 := by
  have H : ∀ x∈symCatalog,∀ i,(symVec x i).natAbs≤2 := by decide +kernel
  exact H x hx

/-- An arbitrary five-axis integer tuple with short symmetric weight
belongs to the certified table, before imposing the mixed-axis condition. -/
theorem axis_catalog (a b c d e : ℤ)
    (h : Q35.axisWeight a b c d e≤10) :
    (a,b,c,d,e)∈Q35.shortAxes.toFinset := by
  let v := Q35.lattice a b c d e
  have hw : OddMoments.weight v≤10 := by
    change OddMoments.weight (Q35.lattice a b c d e)≤10
    rwa [Q35.weight_eq]
  have hz : Phase.freq (OddMoments.energy 17) v=0 := (Q35.kernel v).mpr ⟨a,b,c,d,e,rfl⟩
  have hm := (Q35.relation_iff_mem v hw).mp hz
  change v∈(Q35.shortAxes.map Q35.fromAxes).toFinset at hm
  obtain ⟨x,hx,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rcases x with ⟨a',b',c',d',e'⟩
  change Q35.lattice a' b' c' d' e'=Q35.lattice a b c d e at he
  have h1 := congrFun he (6:Fin 17)
  have h2 := congrFun he (13:Fin 17)
  have h3 := congrFun he (4:Fin 17)
  have h4 := congrFun he (9:Fin 17)
  have h5 := congrFun he (14:Fin 17)
  norm_num [Q35.lattice] at h1 h2 h3 h4 h5
  subst a'; subst b'; subst c'; subst d'; subst e'
  exact List.mem_toFinset.mpr hx

theorem mixed_axis_catalog (a b c d e : ℤ)
    (h : Q35.axisWeight a b c d e≤10)
    (ha : a≠0 ∨ b≠0) (hb : c≠0 ∨ d≠0 ∨ e≠0) :
    (a,b,c,d,e)∈symCatalog :=
  Finset.mem_filter.mpr ⟨axis_catalog a b c d e h,⟨ha,hb⟩⟩

end PathUAM.EvenCentral35
#print axioms PathUAM.EvenCentral35.sym_catalog_card
#print axioms PathUAM.EvenCentral35.sym_counts
#print axioms PathUAM.EvenCentral35.sym_cover
#print axioms PathUAM.EvenCentral35.sym_coeff_bound
#print axioms PathUAM.EvenCentral35.axis_catalog
#print axioms PathUAM.EvenCentral35.mixed_axis_catalog
