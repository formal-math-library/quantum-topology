/-
The orientation signs of the tetrahedra of a triangulated collapsed manifold.
-/
import Canon.Ptolemy.Signs

/-!
# Signs of the tetrahedra of a triangulated collapsed manifold

A homeomorphism of a glued space of tetrahedra onto a 3-manifold with each boundary component
collapsed to a point carries the points of an open tetrahedron, cone points excepted, into the
interior of the manifold. If the manifold is oriented this gives each tetrahedron a sign, also
when a collapsed sphere lies inside it.

## Main definitions

* `Ptolemy.HasCollapseSigns o g h ε`: the numbers `ε` are the signs of the tetrahedra.
-/

noncomputable section

open Filter Topology
open scoped Manifold

universe u v

namespace Ptolemy

/-- The numbers `ε` record, for a homeomorphism `h` of the glued space onto the collapse of the
oriented 3-manifold `M`, whether the identification of each tetrahedron with the standard simplex
preserves the orientation of `M`: near every point `y` of an open tetrahedron `t` that does not
go to a cone point, a map `f` into `M` that lifts `h` has the local sign `ε t` for the orientation
of `t` by the order `0, 1, 2, 3` of its vertices, the edges from `0` to `1`, `2`, `3` forming a
positive basis.

See more: gtz-complex-volume-sl p.15
See more: gtz-complex-volume-sl p.5
Convention: the truncated manifold's orientation is `M`'s, read off the collapsed boundary; agreement is by local degree, so `h` need only be a homeomorphism; each tetrahedron has such `y`, `f`, cone points being finitely many for compact `M`: not empty; order-preserving pairings are a separate condition. -/
def HasCollapseSigns {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) 1 M] (o : Manifold.Orientation (𝓡∂ 3) M) {τ : Type v}
    (g : TetrahedralGluing τ) (h : g.space ≃ₜ BoundaryCollapse M) (ε : τ → ℤ) : Prop :=
  ∀ (t : τ) (y : EuclideanSpace ℝ (Fin 3)) (f : EuclideanSpace ℝ (Fin 3) → M),
    (∀ i, 0 < simplexPoint y i) → f y ∉ (𝓡∂ 3).boundary M →
    (∀ᶠ z in 𝓝 y, ∃ hz : simplexPoint z ∈ stdSimplex ℝ (Fin 4),
      (Quot.mk _ (f z) : BoundaryCollapse M) = h (Quot.mk _ ⟨t, ⟨simplexPoint z, hz⟩⟩)) →
    o.HasLocalSign f y (ε t)

end Ptolemy

end
