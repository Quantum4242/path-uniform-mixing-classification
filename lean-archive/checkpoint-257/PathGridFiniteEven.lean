import PathUAM.PathGridEvenTransport
import PathUAM.PathEvenFiniteGap

/-! Transfer the existing exact finite-sector certificates to the
prescribed grid. No new relation enumeration or coefficient computation. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.GridPathReadout
open EvenParity EvenGlobalCover EvenFourier EvenSectorFourier

theorem even_uniform_grid_of_finite_relations (m : ℕ) (hm : 4≤m)
    (h3 : ¬3∣modulus m) (R : (s : Bool) → Finset (Vec (sectorSize m s)))
    (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ ≠ 0)
    (hR : ∀ (s : Bool) (u : Vec (sectorSize m s)), OddMoments.weight u≤10 →
      (Phase.freq (sectorEnergy m s) u=0 ↔ u∈R s))
    (hg : ∀ s : Bool,0<finiteGap (sectorBias m s) (2*(m:ℝ)+1) (R s)) :
    UniformGridMixing (2*m+1) (m*(m+1)+1) t0 δ :=
  even_uniform_grid_of_sector_spec m
    (sector_spec_of_finite_relations m hm h3 R hR hg) t0 δ hδ hd

end PathUAM.GridPathReadout
#print axioms PathUAM.GridPathReadout.even_uniform_grid_of_finite_relations
