/-
Compressible surfaces in 3-manifolds.
-/
import Canon.Surface.Curve
import Canon.TopManifold.Submanifold

/-!
# Compressible surfaces

A surface in a 3-manifold can be simplified when some embedded disc meets it exactly in the
boundary circle of the disc, and this circle bounds no disc in the surface.  Such a disc is called
a compression disc, and a surface that has one is compressible.

As elsewhere in the library, the surface is a subset of the 3-manifold, and everything is stated
in the topological category.

## Main definition

* `Published2.ThreeManifold.IsCompressible F`: the surface `F` is compressible.
-/

open Topology

namespace Published2.ThreeManifold

variable {M : Type*} [TopologicalSpace M]

/-- The surface `F` in the 3-manifold `M` is **compressible**: it has a compression disc, that is,
a closed disc `D` embedded in `M` that meets `F` exactly in the boundary circle of `D`, where this
circle bounds no disc in `F`.

In detail, `M` is a topological 3-manifold, possibly with boundary, and `F` is a connected surface
that is properly embedded in `M`.  The disc `D` is the image of a topological embedding `d` of the
closed unit disc of `ℂ`, and the points that `d` sends into `F` are those of the unit circle.  The
disc may touch the boundary of `M`, or lie in it.

See more: purcell-hyperbolic-knot-theory p.162
Convention: the interior of a compression disc misses the surface; discs and surfaces are topological, the surface being locally flat, where the source takes smooth ones; the 3-manifold need not be orientable. -/
def IsCompressible (F : Set M) : Prop :=
  TopManifold.IsTopologicalManifold 3 M ∧ TopManifold.IsProperSubmanifold 3 2 F ∧ IsConnected F ∧
    ∃ d : Metric.closedBall (0 : ℂ) 1 → M, IsEmbedding d ∧
      d ⁻¹' F = {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} ∧
      ¬ Surface.BoundsDisk (X := F) (Subtype.val ⁻¹' Set.range d)

end Published2.ThreeManifold
