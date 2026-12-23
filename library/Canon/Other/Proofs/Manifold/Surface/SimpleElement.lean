import Canon.Other.Proofs.Skein.Curves
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Simple elements of the fundamental group of a surface

An element of the fundamental group is simple when its free homotopy class contains a simple
closed curve.
-/

noncomputable section

open scoped Manifold

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {x : M}

/-- A non-trivial element of the fundamental group is simple when a loop representing it is
freely homotopic to a simple closed curve: a family of loops, continuous in both variables,
begins at the based loop and ends at the curve.


-/
def IsSimpleElement (γ : FundamentalGroup M x) : Prop :=
  γ ≠ 1 ∧ ∃ (p : Path x x) (c : SimpleClosedCurve I M) (F : C(unitInterval × unitInterval, M)),
    FundamentalGroup.fromPath (.mk p) = γ ∧ (∀ s, F (0, s) = p s) ∧
      (∀ s : unitInterval, F (1, s) = c s) ∧ ∀ t, F (t, 0) = F (t, 1)

end Canon
