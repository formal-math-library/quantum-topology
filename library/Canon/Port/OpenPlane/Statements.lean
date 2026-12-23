import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Simply connected noncompact surfaces are planes
-/

namespace Port

/-- A σ-compact Hausdorff space that is locally homeomorphic to the plane is a surface without
boundary (its topology has a countable base), and if it is simply connected and not compact then
it is homeomorphic to the complex plane.

Catalogue: qt-thm-w-port-hasplanecharts-nonempty-homeomorph-complex -/
theorem secondCountable_and_nonempty_homeomorph_complex {X : Type*} [TopologicalSpace X]
    [T2Space X] [SigmaCompactSpace X] [ChartedSpace ℂ X] :
    SecondCountableTopology X ∧
      (SimplyConnectedSpace X → ¬ CompactSpace X → Nonempty (X ≃ₜ ℂ)) :=
  sorry

end Port
