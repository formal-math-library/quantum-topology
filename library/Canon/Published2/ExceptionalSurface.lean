import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Set.Card
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Surfaces without an ideal triangulation

A surface with marked points can be cut into triangles with vertices at the marked points, provided
that each boundary circle carries a marked point and that no component is one of a few small
surfaces: a sphere with at most two marked points, or a disc with at most two marked points on its
rim and none inside.

## Main definition

* `Published2.ExceptionalSurface.HasExceptionalComponent 𝓜 M`: the surface has such a component.
-/

open Metric

namespace Published2.ExceptionalSurface

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (𝓜 : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- Some component of the surface `S` with the marked points `M` is **exceptional**: it has at most
two marked points and is a sphere, or a disc whose marked points all lie on the boundary. These are
the surfaces that admit no ideal triangulation, although each boundary circle has a marked point.

See more: hiatt-quantum-traces p.3
Convention: a surface with several components has an exceptional one if one of them is exceptional; a sphere or disc without any marked point, which the source leaves out beforehand, counts as exceptional too. -/
def HasExceptionalComponent (M : Finset S) : Prop :=
  ∃ x : S, ((M : Set S) ∩ connectedComponent x).ncard ≤ 2 ∧
    (Nonempty (connectedComponent x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∨
      Nonempty (connectedComponent x ≃ₜ closedBall (0 : ℂ) 1) ∧
        (M : Set S) ∩ connectedComponent x ⊆ 𝓜.boundary S)

end Published2.ExceptionalSurface
