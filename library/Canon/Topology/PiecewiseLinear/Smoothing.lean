import Canon.Topology.PiecewiseLinear.LocallyFinite
import Canon.Topology.PiecewiseLinear.PiecewiseDifferentiable

/-!
# Smooth triangulations and compatible smooth structures

* `SpaceTriangulation.IsSmooth I T`: a Whitehead triangulation of a smooth manifold.
* `SpaceTriangulation.IsCompatibleSmoothing I T`: the smooth structure of the manifold is
  compatible with the piecewise linear structure of a triangulation.
-/

noncomputable section

open scoped Manifold ContDiff

universe u v w

namespace SpaceTriangulation

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {H : Type*} [TopologicalSpace H]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] {E : Type v} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- A triangulation of a smooth manifold `M`, possibly with boundary, is smooth, a Whitehead
triangulation, when on each closed simplex the map to `M` is smooth with injective differential
at every point of the simplex: near each point, its expression in a chart extends to a smooth map
into the model vector space whose derivative is injective on the directions of the simplex.

Convention: smoothness on a closed simplex means that the chart expression extends smoothly near each of its points, so simplices may lie in the boundary.

See more: standard textbooks
See more: fnop-foundations-four-manifolds p.18 -/
def IsSmooth (I : ModelWithCorners ℝ G H) (T : SpaceTriangulation M E) : Prop :=
  T.complex.IsPiecewiseSmoothImmersion I fun x => T.homeo x

/-- The smooth structure of `M` is compatible with the triangulation `T` when there is a smooth
triangulation `S` of `M` such that the comparison map from the polyhedron of `T` to that of `S`,
`S.homeo⁻¹ ∘ T.homeo`, is a piecewise linear homeomorphism.

See more: standard textbooks
See more: fnop-foundations-four-manifolds p.18 -/
def IsCompatibleSmoothing (I : ModelWithCorners ℝ G H) (T : SpaceTriangulation M E) : Prop :=
  ∃ (F : Type v) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (S : SpaceTriangulation M F),
    S.IsSmooth I ∧
      Geometry.SimplicialComplex.IsPLHomeomorphism (T.homeo.toEquiv.trans S.homeo.symm.toEquiv)

end SpaceTriangulation
