/-
Triangulations of pseudo-manifolds from coning the boundary of a triangulated 3-manifold.
-/
import Canon.TopManifold.Basic
import Canon.TopManifold.Boundary
import Canon.Topology.PiecewiseLinear.Pachner
import Canon.Triangulation.Basic

/-!
# Coning the boundary of a triangulated 3-manifold

A compact 3-manifold with boundary becomes a closed pseudo-manifold when each component of its
boundary is coned to a point, with one cone point for each component.  A triangulation of the
manifold gives one of the pseudo-manifold: its tetrahedra and a cone over each triangle of the
boundary, glued along their common triangles.

## Main definitions

* `Published3.IsConedGluing T g v`: the gluing `g` of tetrahedra arises in this way from the
  triangulation `T` of a 3-manifold.
-/

namespace Published3

variable {M : Type*} [TopologicalSpace M] {τ : Type*}

/-- The gluing `g` of tetrahedra is the **triangulation obtained by coning the boundary** of the
compact 3-manifold `M` with the triangulation `T`: each component of the boundary is coned to a
point of its own, which gives a closed pseudo-manifold.  The vertex `a` of the tetrahedron `t` of
the gluing is `v t a`: a vertex of `T`, or the cone point of a component of the boundary.

The tetrahedra are those of `T` and one for each triangle of the boundary, which is joined to the
cone point of the component that contains it.  Two faces are glued exactly when they are the same
triangle, and each vertex is glued to the same vertex.

See more: rst-traversing-three-manifold p.3
Convention: the triangulation of the manifold is a simplicial one, given by a finite complex, so that M is compact; a closed manifold is allowed, and then there is nothing to cone. -/
structure IsConedGluing (T : TriangulationB M) (g : TetrahedralGluing τ)
    (v : τ → Fin 4 → Fin T.numVertices ⊕ ConnectedComponents (TopManifold.boundary 3 M)) :
    Prop where
  /-- The space `M` is a 3-manifold, possibly with boundary. -/
  isTopologicalManifold : TopManifold.IsTopologicalManifold 3 M
  /-- The tetrahedra are those of `T` and the cones over the triangles of the boundary. -/
  bijOn : Set.BijOn (fun t => Set.range (v t)) Set.univ
    ({s | ∃ q ∈ T.faces, q.card = 4 ∧ s = Sum.inl '' q} ∪
      {s | ∃ r ∈ T.faces, ∃ C, r.card = 3 ∧
        T.simplex r ⊆ Subtype.val '' (ConnectedComponents.mk ⁻¹' {C}) ∧
        s = insert (Sum.inr C) (Sum.inl '' r)})
  /-- Two faces with the same vertices are glued. -/
  partner_eq : ∀ f f' : τ × Fin 4, f ≠ f' → v f.1 '' {f.2}ᶜ = v f'.1 '' {f'.2}ᶜ → g.partner f = f'
  /-- Each vertex of a face is glued to the same vertex. -/
  vertexMap_eq : ∀ (f : τ × Fin 4) (a : Fin 4), a ≠ f.2 →
    v (g.partner f).1 (g.vertexMap f a) = v f.1 a

end Published3
