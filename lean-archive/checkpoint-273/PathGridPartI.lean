import PathUAM.PathGridOddCertificates
import PathUAM.PathGridSmallOdd
import PathUAM.PathZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZPartI

/-! Part I, prescribed algebraic grid. Reuse the original exhaustive
relation classification and the same cost bounds, with grid readout. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.GridPathReadout
open OddMoments OddSupport FreeMoments GeneralOddBudget OddCostBounds RelationCoverage

theorem odd_grid_of_cost_cases (m : ℕ) (hm : 3≤m) (h3 : ¬3∣2*m+1)
    (S : Finset (Fin m → ℤ))
    (hS : ∀ v : Fin m → ℤ, weight v≤10 → (Phase.freq (energy m) v=0 ↔ v∈S))
    (hcase : let E := ∑ c∈(S.erase 0).filter Relevant, relationCost m c
      (27≤m ∧ E≤non35 m) ∨ (87≤m ∧ E≤allTypes m) ∨
      (12≤m ∧ E≤56448/(m:ℝ)^2) ∨ E≤0)
    (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ≠0) :
    UniformGridMixing (2*m) (m^2+1) t0 δ := by
  apply odd_grid_of_relation_cost m hm h3 S hS _ t0 δ hδ hd
  rw [total_cost_restrict]
  dsimp only at hcase
  rcases hcase with h|h|h|h
  · have hn : (27:ℝ)≤m := by exact_mod_cast h.1
    have hb := non35_lt m hn
    linarith [h.2]
  · have hn : (87:ℝ)≤m := by exact_mod_cast h.1
    have hb := allTypes_lt m hn
    linarith [h.2]
  · have hn : (12:ℝ)≤m := by exact_mod_cast h.1
    have hb := pure5_le m hn
    linarith [h.2]
  · linarith

theorem odd_grid_partI (m : ℕ) (hm : 1≤m) (h3 : ¬3∣2*m+1)
    (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ≠0) :
    UniformGridMixing (2*m) (m^2+1) t0 δ := by
  classical
  by_cases h2 : m=2
  · subst m
    exact odd_uniform_grid_five_seven 2 (Or.inl rfl) t0 δ hδ hd
  have hm3 : 3≤m := by
    by_contra! h
    have h1 : m=1 := by omega
    subst m
    exact h3 (by decide)
  by_cases h17 : m=17
  · subst m
    exact odd_grid_q35 t0 δ hδ hd
  let S := OddSupport.relationBall m 10
  let R := (S.erase 0).filter OddSupport.Relevant
  have hR (c : Fin m → ℤ) (hc : c∈R) : Covered m c := by
    have H := Finset.mem_filter.mp hc
    have he := Finset.mem_erase.mp H.1
    have hz := (OddSupport.mem_relationBall 10 c).mp he.2
    exact exhaustive m c h3 he.1 H.2 hz.2
  apply odd_grid_of_cost_cases m hm3 h3 S (OddSupport.relationBall_spec 10) _ t0 δ hδ hd
  change (27≤m ∧ (∑ c∈R, relationCost m c)≤non35 m) ∨
    (87≤m ∧ (∑ c∈R, relationCost m c)≤allTypes m) ∨
    (12≤m ∧ (∑ c∈R, relationCost m c)≤56448/(m:ℝ)^2) ∨
    (∑ c∈R, relationCost m c)≤0
  by_cases h35 : 35∣2*m+1
  · obtain ⟨g,hg⟩ := h35
    have hg3 : ¬3∣g := by
      intro h
      obtain ⟨k,hk⟩ := h
      apply h3
      exact ⟨35*k,by rw [hg,hk] <;> ring⟩
    have hg5 : 5≤g := by
      by_contra! h
      have hh : g=0 ∨ g=1 ∨ g=2 ∨ g=3 ∨ g=4 := by omega
      rcases hh with rfl|rfl|rfl|rfl|rfl
      · omega
      · omega
      · omega
      · exact hg3 (by decide)
      · omega
    exact Or.inr (Or.inl ⟨by omega,PartI.full_cost m (by omega) R hR⟩)
  · by_cases h27 : 27≤m
    · exact Or.inl ⟨h27,PartI.non35_cost m (by omega) h35 R hR⟩
    · exact Or.inr (Or.inr (PartI.small_cost m (by omega) (by omega) h35 R hR))

end PathUAM.GridPathReadout
#print axioms PathUAM.GridPathReadout.odd_grid_of_cost_cases
#print axioms PathUAM.GridPathReadout.odd_grid_partI
