/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Topology.PiecewiseLinear.Pachner
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Ideal triangulations of compact manifolds with boundary

A compact 3-manifold with boundary gives a pseudo 3-manifold by collapsing each boundary
component to a point.  An ideal triangulation of the manifold is a gluing of tetrahedra for this
space whose vertices are exactly the collapsed points.

## Main definitions

* `BoundaryCollapse`, `BoundaryCollapse.conePoints`: the collapsed space and its cone points.
* `TetrahedralGluing.InjectiveOnInteriors`: no simplex is folded onto itself.
* `CollapsedIdealTriangulation`: ideal triangulations.
* `TetrahedralGluing.IsTwoThreeMove`: the 2–3 move up to isomorphism of gluings.
-/

noncomputable section

open scoped Manifold

universe u v

variable (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- The space obtained from `M` by collapsing each connected component of its boundary to a
point, with the quotient topology.

See more: rst-traversing-three-manifold p.3 -/
abbrev BoundaryCollapse : Type u :=
  Quot fun x y : M =>
    x ∈ (𝓡∂ 3).boundary M ∧ y ∈ connectedComponentIn ((𝓡∂ 3).boundary M) x

/-- The cone points of the collapsed space: the images of the boundary points.

See more: rst-traversing-three-manifold p.3 -/
def BoundaryCollapse.conePoints : Set (BoundaryCollapse M) :=
  Quot.mk _ '' (𝓡∂ 3).boundary M

/-- The projection of the tetrahedra to the glued space is injective on the interior of each
simplex: two points of one tetrahedron with the same vanishing barycentric coordinates are glued
together only if they are equal.  Faces may be identified along their boundaries, and the ends of
an edge may be glued, but no edge is folded onto itself. -/
def TetrahedralGluing.InjectiveOnInteriors {τ : Type v} (g : TetrahedralGluing τ) : Prop :=
  ∀ (t : τ) (x y : stdSimplex ℝ (Fin 4)),
    (∀ a, (x : Fin 4 → ℝ) a = 0 ↔ (y : Fin 4 → ℝ) a = 0) →
      Quot.mk g.Glued ⟨t, x⟩ = Quot.mk g.Glued ⟨t, y⟩ → x = y

/-- An ideal triangulation of a compact 3-manifold with boundary `M`: finitely many tetrahedra
with their faces glued in pairs by affine maps, no simplex folded onto itself, and a homeomorphism
of the glued space onto `M` with each boundary component collapsed, which carries the set of
vertices onto the set of cone points.

Convention: ideal is relative to `M`: the vertices are exactly the cone points, so none comes from a point of `M` off the boundary (over a boundary sphere the vertex is material, its link being a sphere); `M` carries no chosen PL structure, so the identification with the collapsed manifold is a homeomorphism.

See more: rst-traversing-three-manifold p.12
See more: rst-traversing-three-manifold p.11
See more: rst-traversing-three-manifold p.3 -/
structure CollapsedIdealTriangulation where
  /-- The number of tetrahedra. -/
  n : ℕ
  /-- The tetrahedra and the pairing of their faces. -/
  gluing : TetrahedralGluing (Fin n)
  /-- On the interior of each simplex of a tetrahedron the projection to the glued space is
  injective. -/
  injectiveOnInteriors : gluing.InjectiveOnInteriors
  /-- The homeomorphism of the glued space onto the collapsed manifold. -/
  homeo : gluing.space ≃ₜ BoundaryCollapse M
  /-- The vertices go exactly onto the cone points. -/
  image_vertices :
    homeo '' Set.range (fun x : Fin n × Fin 4 => gluing.vertex x.1 x.2) =
      BoundaryCollapse.conePoints M

namespace TetrahedralGluing

/-- The gluing `L` arises from the gluing `K` by a 2–3 move, up to combinatorial isomorphism of
both: two distinct tetrahedra with a common face are replaced by three around the new edge that
joins the opposite vertices, and all other gluings are kept.

See more: rst-traversing-three-manifold p.7 -/
def IsTwoThreeMove {σ σ' : Type v} (K : TetrahedralGluing σ) (L : TetrahedralGluing σ') : Prop :=
  ∃ (τ : Type v) (K₀ : TetrahedralGluing (τ ⊕ Fin 2)) (L₀ : TetrahedralGluing (τ ⊕ Fin 3)),
    IsMove23 K₀ L₀ ∧ K.IsIso K₀ ∧ L.IsIso L₀

end TetrahedralGluing
