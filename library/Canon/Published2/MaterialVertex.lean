import Canon.NormalSurface.Gluing

/-!
# Material vertices of a gluing of tetrahedra

Around a vertex the space of a gluing of tetrahedra is a cone over the link of the vertex, the
surface that the small triangles at the corners form. It looks like the space around a point of a
3-manifold exactly when this surface is a sphere.

* `Published2.MaterialVertex.IsMaterial`: the link of a vertex is a sphere.
-/

namespace Published2.MaterialVertex

universe u

variable {τ : Type u} (g : TetrahedralGluing τ)

/-- The point `v` of the space of a gluing is a material vertex: it is a vertex, and the surface
that cuts it off, with one small triangle in each corner of a tetrahedron at `v`, is a 2-sphere.

See more: rst-traversing-three-manifold p.11 -/
def IsMaterial (v : g.space) : Prop :=
  ∃ S, g.IsVertexLink v S ∧ Nonempty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

end Published2.MaterialVertex
