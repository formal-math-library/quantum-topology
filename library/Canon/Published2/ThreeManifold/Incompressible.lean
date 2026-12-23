/-
Surfaces in 3-manifolds that are incompressible in the sense of fundamental groups.
-/
import Canon.Manifold3.BoundaryParallel
import Canon.Manifold3.Incompressible
import Canon.TopManifold.Submanifold

/-!
# Incompressible surfaces, in the sense of fundamental groups

Two conditions on a surface `S` in a 3-manifold `M` go by the name of incompressible.  The first,
`Manifold3.IsIncompressible`, is about embedded discs with boundary on `S`.  The second, stronger
one asks that the fundamental group of `S` inject into that of `M`.  By the loop theorem the two
agree for two-sided surfaces; a one-sided surface can satisfy the first and not the second.

## Main definition

* `Published2.ThreeManifold.IsPi1Incompressible S`: the properly embedded surface `S` is
  incompressible in the second sense.
-/

namespace Published2.ThreeManifold

variable {M : Type*} [TopologicalSpace M]

/-- The subset `S` of the 3-manifold `M` is an *incompressible surface in the sense of fundamental
groups*, also called strongly incompressible.

* `S` is a properly embedded surface: a closed, locally flat subset with boundary `S ∩ ∂M`.  It is
  not empty, and it may have several components.
* No component of `S` is a 2-sphere, a projective plane, or a disc that is parallel into the
  boundary of `M`.
* The inclusion of `S` in `M` is injective on fundamental groups, at every base point of `S`.

See more: thurston-gt3m-notes p.82
Convention: surfaces are properly embedded, topological and locally flat, so none lies in `∂M`; they need not be connected, compact or two-sided, and the excluded surfaces are excluded as components; "pushed into `∂M`" is read as parallel into `∂M`. -/
structure IsPi1Incompressible (S : Set M) : Prop where
  /-- The ambient space is a 3-manifold, possibly with boundary. -/
  isTopologicalManifold : TopManifold.IsTopologicalManifold 3 M
  /-- The subset is a properly embedded surface. -/
  isProperSubmanifold : TopManifold.IsProperSubmanifold 3 2 S
  /-- The surface is not empty. -/
  nonempty : S.Nonempty
  /-- No component is a 2-sphere. -/
  not_sphere : ∀ x ∈ S, ¬ Nonempty
    (connectedComponentIn S x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  /-- No component is a projective plane. -/
  not_projectivePlane : ∀ x ∈ S, ¬ Surface.IsProjectivePlane (connectedComponentIn S x)
  /-- No component is a boundary-parallel disc. -/
  not_disc : ∀ x ∈ S, Nonempty (connectedComponentIn S x ≃ₜ Metric.closedBall (0 : ℂ) 1) →
    ¬ Manifold3.IsBoundaryParallel (connectedComponentIn S x)
  /-- The inclusion is injective on fundamental groups. -/
  isPi1Injective : Manifold3.IsPi1Injective S

end Published2.ThreeManifold
