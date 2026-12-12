import PathUAM.PathEvenPureSignatureCount

/-! DP III §4.4: finite counting bridge for a central length-five
component and a pure length-five companion. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenCentral35
open EvenPrimePairMass
variable {m : ℕ}

theorem pure_weight_five (U : Finset (Fin m)) (c : Fin m → ℤ)
    (hU : ∀ i,c i≠0 → i∈U)
    (h3 : ¬ 3∣EvenParity.modulus m)
    (hz : Phase.freq (EvenParity.energy m) c=0)
    (hp : EvenPrimePartition.NoMixed m c)
    (hw : OddMoments.weight c=5) (hn : ∃ i,c i≠0) :
    Single U c 5 1 := by
  rcases single_or_double U c hU h3 (by omega) hz hp hn with h|h|h|h
  · exact h
  · have H := single_signature U c 5 2 h; omega
  · have H := single_signature U c 7 1 h; omega
  · have H := double_signature U c h; omega

theorem companion_count (U : Finset (Fin m))
    (A R : Finset (Fin m → ℤ)) (hA : A.card≤2)
    (hR : ∀ c∈R, ∃ a∈A, ∃ b : Fin m → ℤ, Single U b 5 1 ∧ c=a+b) :
    R.card≤4*(U.card/5) := by
  classical
  let B := R.biUnion (fun c => A.image (fun a => c-a))
  let C := B.filter (fun b => Single U b 5 1)
  have hC : C.card≤2*(U.card/5) :=
    single_count_unconditional U 5 1 (by decide) (by decide) C
      (fun b hb => (Finset.mem_filter.mp hb).2)
  let D := (A.product C).image (fun z => z.1+z.2)
  have hs : R⊆D := by
    intro c hc
    obtain ⟨a,ha,b,hb,he⟩ := hR c hc
    have hB : b∈B := by
      apply Finset.mem_biUnion.mpr
      refine ⟨c,hc,Finset.mem_image.mpr ⟨a,ha,?_⟩⟩
      rw [he]
      abel
    exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr
      ⟨ha,Finset.mem_filter.mpr ⟨hB,hb⟩⟩,he.symm⟩
  have H := (Finset.card_le_card hs).trans Finset.card_image_le
  rw [Finset.card_product] at H
  exact H.trans (by
    have H' := Nat.mul_le_mul hA hC
    omega)

end PathUAM.EvenCentral35
#print axioms PathUAM.EvenCentral35.pure_weight_five
#print axioms PathUAM.EvenCentral35.companion_count
