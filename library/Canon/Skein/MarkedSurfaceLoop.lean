import Canon.Skein.MarkedSurface
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Loops in a marked surface

A curve in a marked surface `(Σ, M)` is an immersion of a compact connected one-dimensional
manifold whose end points go to marked points and whose interior avoids them. A loop is a curve
without end points: its source is a closed one-dimensional manifold, for instance the circle,
and no point of it is sent to a marked point.

## Main definition

* `Skein.MarkedSurface.IsLoop S x`: the map `x : C → F` is a loop in the marked surface `S` on
  `(F, B)`.
-/

open scoped Manifold ContDiff

namespace Skein.MarkedSurface

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {B : Set F}

/-- A **loop** in the marked surface `(F, B)`: a curve without end points. It is an immersion
`x : C → F` of a compact connected one-dimensional manifold `C` without boundary, that is, a
smooth map whose differential is injective at every point, and it sends no point of `C` to a
marked point. The source `C` is a compact connected Hausdorff smooth manifold modelled on the
real line, so that it has no boundary points.

See more: muller-skein-cluster-marked-surfaces p.8
See more: muller-skein-cluster-marked-surfaces p.8
Convention: the marked surface is a `Skein.MarkedSurface`, which need not be compact; the source asks for a compact surface. The condition does not depend on the orientation of the surface. -/
def IsLoop (_S : MarkedSurface F B) {C : Type*} [TopologicalSpace C] [T2Space C] [CompactSpace C]
    [ConnectedSpace C] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) C] [IsManifold (𝓡 1) ∞ C]
    (x : C → F) : Prop :=
  ContMDiff (𝓡 1) (𝓡∂ 2) ∞ x ∧ (∀ c, Function.Injective (mfderiv (𝓡 1) (𝓡∂ 2) x c)) ∧
    ∀ c, x c ∉ B

end Skein.MarkedSurface
