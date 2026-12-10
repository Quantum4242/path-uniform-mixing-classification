import PathUAM.PathZZZZZZZZZZZZZZZZZClassCosts
import PathUAM.PathZZZZZZZZZZQ35Relations

/-! DP I §3.4: classify the relevant central conductor-35 arrays using
 the existing, exhaustive radius-ten axis table. The finite statements
 are checked by ordinary kernel reduction. Transport to an arbitrary
 ambient q, and the noncentral array analysis, are separate obligations. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.Central35Shapes
open OddMoments OddSupport ClassCosts

def pureAxes : Finset Q35.Axes := [
  (0,0,-1,0,1),(0,0,-1,1,0),(0,0,0,-1,1),
  (0,0,0,1,-1),(0,0,1,-1,0),(0,0,1,0,-1)].toFinset

def fiveAxes : Finset Q35.Axes := [
  (0,1,-1,0,0),(0,1,0,-1,0),(0,1,0,0,-1),
  (1,0,-1,0,0),(1,0,0,-1,0),(1,0,0,0,-1)].toFinset

def doubleAxes : Finset Q35.Axes := {(-2,-2,2,2,2)}

def relevantAxes : Finset Q35.Axes := Q35.shortAxes.toFinset.filter
  (fun a => 0 < weight (Q35.fromAxes a) ∧ Relevant (Q35.fromAxes a))

local instance (v : Q35.Vec) : Decidable (ShapeI v) := by unfold ShapeI; infer_instance
local instance (v : Q35.Vec) : Decidable (ShapeII v) := by unfold ShapeII; infer_instance
local instance (v : Q35.Vec) : Decidable (ShapeVI v) := by unfold ShapeVI; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem relevant_axes_exact : relevantAxes = pureAxes ∪ fiveAxes ∪ doubleAxes := by decide +kernel

set_option maxRecDepth 100000 in
theorem pure_shapes : ∀ a ∈ pureAxes, ShapeI (Q35.fromAxes a) := by decide +kernel

set_option maxRecDepth 100000 in
theorem five_shapes : ∀ a ∈ fiveAxes, ShapeII (Q35.fromAxes a) := by decide +kernel

set_option maxRecDepth 100000 in
theorem double_shapes : ∀ a ∈ doubleAxes, ShapeVI (Q35.fromAxes a) := by decide +kernel

theorem axis_counts : pureAxes.card = 6 ∧ fiveAxes.card = 6 ∧ doubleAxes.card = 1 := by decide

def pureVectors : Finset Q35.Vec := pureAxes.image Q35.fromAxes
def fiveVectors : Finset Q35.Vec := fiveAxes.image Q35.fromAxes
def doubleVectors : Finset Q35.Vec := doubleAxes.image Q35.fromAxes

theorem vector_counts : pureVectors.card ≤ 6 ∧ fiveVectors.card ≤ 6 ∧ doubleVectors.card ≤ 1 := by
  obtain ⟨h1,h2,h3⟩ := axis_counts
  constructor
  · unfold pureVectors; rw [← h1]; exact Finset.card_image_le
  constructor
  · unfold fiveVectors; rw [← h2]; exact Finset.card_image_le
  · unfold doubleVectors; rw [← h3]; exact Finset.card_image_le

theorem pure_vector_shape (v : Q35.Vec) (h : v ∈ pureVectors) : ShapeI v := by
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
  exact pure_shapes a ha

theorem five_vector_shape (v : Q35.Vec) (h : v ∈ fiveVectors) : ShapeII v := by
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
  exact five_shapes a ha

theorem double_vector_shape (v : Q35.Vec) (h : v ∈ doubleVectors) : ShapeVI v := by
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
  exact double_shapes a ha

/-- The central q=35 spectral relations relevant to the oriented Fourier
correction lie in the three certified finite families. -/
theorem central_cover (v : Q35.Vec) (hw : 0 < weight v) (hr : Relevant v)
    (hz : Phase.freq (energy 17) v = 0) :
    v ∈ pureVectors ∪ fiveVectors ∪ doubleVectors := by
  have hv := (Q35.relation_iff_mem v hr.1).mp hz
  change v ∈ (Q35.shortAxes.map Q35.fromAxes).toFinset at hv
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  have hmem : a ∈ relevantAxes := by
    simp only [relevantAxes,Finset.mem_filter,List.mem_toFinset]
    exact ⟨ha,hw,hr⟩
  rw [relevant_axes_exact] at hmem
  rcases Finset.mem_union.mp hmem with hab|hc
  · apply Finset.mem_union.mpr; left
    rcases Finset.mem_union.mp hab with ha|hb
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨a,ha,rfl⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨a,hb,rfl⟩))
  · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨a,hc,rfl⟩))

end PathUAM.Central35Shapes
#print axioms PathUAM.Central35Shapes.relevant_axes_exact
#print axioms PathUAM.Central35Shapes.pure_shapes
#print axioms PathUAM.Central35Shapes.five_shapes
#print axioms PathUAM.Central35Shapes.double_shapes
#print axioms PathUAM.Central35Shapes.axis_counts
#print axioms PathUAM.Central35Shapes.vector_counts
#print axioms PathUAM.Central35Shapes.pure_vector_shape
#print axioms PathUAM.Central35Shapes.five_vector_shape
#print axioms PathUAM.Central35Shapes.double_vector_shape
#print axioms PathUAM.Central35Shapes.central_cover
