/-
Small 3-manifolds: every incompressible surface is boundary parallel.
-/
import Canon.Manifold3.Small

/-!
# Small 3-manifolds, by their incompressible surfaces

A 3-manifold is small when every incompressible surface in it is parallel to its boundary.
This file states the notion in that form.  The manifold is a topological space `M` that is a
topological 3-manifold, possibly with boundary (`TopManifold.IsTopologicalManifold 3 M`).  A
surface is a subset `S : Set M`, as in `Manifold3.IsIncompressible`, `Manifold3.IsTwoSided` and
`Manifold3.IsBoundaryParallel`, and the boundary of `M` is the intrinsic one,
`TopManifold.boundary 3 M`.

## Main definitions

* `ThreeManifold.IsSmall.IsIncompressibleSurface S`: `S` is a compact, connected, two-sided,
  properly embedded surface that is incompressible, or is a 2-sphere bounding no 3-ball.
* `ThreeManifold.IsSmall M`: `M` is a 3-manifold, and every such surface of `M` is boundary
  parallel.

`Manifold3.IsSmall M` says, of any space `M`, that no surface of `M` is of this kind and not
boundary parallel.  On 3-manifolds the two agree, which is proved with the tests.
-/

namespace ThreeManifold

variable {M : Type*} [TopologicalSpace M]

/-- The incompressible surfaces of a space `M` that smallness is about: the subset `S` is a
properly embedded surface (a proper 2-dimensional submanifold, with or without boundary),
compact, connected and two-sided, and it is incompressible, or it is a 2-sphere that bounds no
3-ball in `M`.  The standard 2-sphere is the unit sphere of `ℝ³`. -/
def IsSmall.IsIncompressibleSurface (S : Set M) : Prop :=
  TopManifold.IsProperSubmanifold 3 2 S ∧ IsCompact S ∧ IsConnected S ∧
    Manifold3.IsTwoSided S ∧
    (Manifold3.IsIncompressible S ∨
      (Nonempty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
        ¬ Manifold3.BoundsBall S))

/-- The space `M` is a *small* 3-manifold: it is a topological 3-manifold, possibly with
boundary, and every incompressible surface in `M` is boundary parallel.  Equivalently, no surface
in `M` is at once incompressible and not parallel to the boundary of `M`.

The surfaces are the compact, connected, two-sided, properly embedded ones, with or without
boundary.  Those with boundary have to count: the source goes on to prove that `V(M)` has finite
dimension for small `M` (Theorem 11), and a solid torus, whose `V` is a polynomial ring, contains
no closed incompressible surface.  It is not small here, since its meridian disc is
incompressible and not boundary parallel.  A 2-sphere, which `Manifold3.IsIncompressible` sets
aside, counts as incompressible when it bounds no 3-ball, so `S² × S¹` is not small.  A space
that is not a 3-manifold, such as the plane or a point, is not small.

See more: bullock-characters p.16
Convention: surfaces are compact, connected, two-sided, properly embedded, with or without boundary (as we read it, the source's Theorem 11, small implies dim V(M) < ∞, fails for a solid torus if only closed ones count); a 2-sphere is incompressible when it bounds no 3-ball; a space that is not a 3-manifold is not small.
-/
def IsSmall (M : Type*) [TopologicalSpace M] : Prop :=
  TopManifold.IsTopologicalManifold 3 M ∧
    ∀ S : Set M, IsSmall.IsIncompressibleSurface S → Manifold3.IsBoundaryParallel S

end ThreeManifold
