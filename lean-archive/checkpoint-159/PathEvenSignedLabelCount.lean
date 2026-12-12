import PathUAM.PathZZZOddMoments

/-! DP III §4.2. Independent finite signed-label counting. The relation
coverage and parity-sector packing are separate geometric obligations. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenSignedLabelCount
variable {α G : Type*} [DecidableEq α] [AddCommGroup G]

def signed (v : α → G) (a : α) (b : Bool) : G :=
  if b then v a else -v a

def oneFamily [DecidableEq G] (U : Finset α) (v : α → G) : Finset G :=
  (U.product (Finset.univ : Finset Bool)).image (fun x => signed v x.1 x.2)

theorem one_mem [DecidableEq G] (U : Finset α) (v : α → G)
    (a : α) (ha : a∈U) (b : Bool) :
    signed v a b∈oneFamily U v := by
  exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,Finset.mem_univ _⟩,rfl⟩

theorem one_card [DecidableEq G] (U : Finset α) (v : α → G) :
    (oneFamily U v).card≤2*U.card := by
  unfold oneFamily
  calc
    _ ≤ (U.product (Finset.univ : Finset Bool)).card := Finset.card_image_le
    _ = 2*U.card := by simp [Finset.card_product,Nat.mul_comm]

/-- For a fixed unordered support pair K, choose the positive labels L.
This avoids a factor of two from ordering the two distinct supports. -/
def choices [DecidableEq G] (K : Finset α) (v : α → G) : Finset G :=
  K.powerset.image (fun L => ∑ a∈K, if a∈L then v a else -v a)

def twoFamily [DecidableEq G] (U : Finset α) (v : α → G) : Finset G :=
  (U.powersetCard 2).biUnion (fun K => choices K v)

theorem choices_card [DecidableEq G] (K : Finset α) (v : α → G)
    (hK : K.card=2) : (choices K v).card≤4 := by
  unfold choices
  calc
    _ ≤ K.powerset.card := Finset.card_image_le
    _ = 4 := by rw [Finset.card_powerset,hK]; decide

theorem two_mem [DecidableEq G] (U : Finset α) (v : α → G)
    (a b : α) (ha : a∈U) (hb : b∈U) (hne : a≠b)
    (s t : Bool) :
    signed v a s+signed v b t∈twoFamily U v := by
  classical
  let K : Finset α := {a,b}
  let L := K.filter (fun x => if x=a then s=true else t=true)
  have hK : K∈U.powersetCard 2 := by
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_,by simp [K,hne]⟩
    intro x hx
    simp only [K,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl <;> assumption
  apply Finset.mem_biUnion.mpr
  refine ⟨K,hK,Finset.mem_image.mpr ⟨L,Finset.mem_powerset.mpr (Finset.filter_subset _ _),?_⟩⟩
  have haL : a∈L ↔ s=true := by simp [L,K]
  have hbL : b∈L ↔ t=true := by simp [L,K,hne.symm]
  change (∑ x∈K, if x∈L then v x else -v x)=_
  rw [show K=insert a {b} by rfl,Finset.sum_insert (by simp [hne]),Finset.sum_singleton]
  simp only [haL,hbL,signed]

theorem two_card_choose [DecidableEq G] (U : Finset α) (v : α → G) :
    (twoFamily U v).card≤4*(U.card.choose 2) := by
  classical
  unfold twoFamily
  calc
    _ ≤ ∑ K∈U.powersetCard 2,(choices K v).card := Finset.card_biUnion_le
    _ ≤ ∑ _K∈U.powersetCard 2,(4:ℕ) := by
      apply Finset.sum_le_sum
      intro K hK
      exact choices_card K v (Finset.mem_powersetCard.mp hK).2
    _ = 4*(U.card.choose 2) := by
      simp [Finset.card_powersetCard,Nat.mul_comm]

/-- Finite signed label coverage gives a relation multiplicity bound
without assuming distinct signed vectors for distinct labels. -/
theorem one_count [DecidableEq G] (U : Finset α) (v : α → G) (R : Finset G)
    (hR : ∀ z∈R, ∃ a∈U, ∃ b : Bool, z=signed v a b) :
    R.card≤2*U.card := by
  apply le_trans (Finset.card_le_card (t:=oneFamily U v) ?_) (one_card U v)
  intro z hz
  obtain ⟨a,ha,b,rfl⟩ := hR z hz
  exact one_mem U v a ha b

theorem two_count [DecidableEq G] (U : Finset α) (v : α → G) (R : Finset G)
    (hR : ∀ z∈R, ∃ a∈U, ∃ b∈U, a≠b ∧
      ∃ s t : Bool, z=signed v a s+signed v b t) :
    R.card≤4*(U.card.choose 2) := by
  apply le_trans (Finset.card_le_card (t:=twoFamily U v) ?_) (two_card_choose U v)
  intro z hz
  obtain ⟨a,ha,b,hb,hne,s,t,rfl⟩ := hR z hz
  exact two_mem U v a b ha hb hne s t

end PathUAM.EvenSignedLabelCount
#print axioms PathUAM.EvenSignedLabelCount.one_mem
#print axioms PathUAM.EvenSignedLabelCount.one_card
#print axioms PathUAM.EvenSignedLabelCount.choices_card
#print axioms PathUAM.EvenSignedLabelCount.two_mem
#print axioms PathUAM.EvenSignedLabelCount.two_card_choose
#print axioms PathUAM.EvenSignedLabelCount.one_count
#print axioms PathUAM.EvenSignedLabelCount.two_count
