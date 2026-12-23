/-
The abstract simplicial complex of the vertex sets of a gluing of tetrahedra.
-/
import Canon.Topology.ThreeManifold.IdealTriangulation
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic

/-!
# The vertex scheme of a gluing of tetrahedra

The vertices of the tetrahedra of a gluing become vertices of the glued space.  The sets of vertices
that lie in one tetrahedron form an abstract simplicial complex.  If every simplex of the gluing has
different vertices and is determined by them, this complex is the triangulation; in general it
remembers less.

## Main definitions

* `Published2.GluingComplex.vertexScheme`: the vertex scheme of a gluing of tetrahedra.
-/

namespace Published2.GluingComplex

variable {τ : Type*}

/-- The **vertex scheme** of a gluing of tetrahedra: the abstract simplicial complex on the vertices
of the glued space in which a nonempty finite set of vertices is a simplex when all of them are
vertices of one tetrahedron.

See more: standard textbooks -/
def vertexScheme (g : TetrahedralGluing τ) : AbstractSimplicialComplex g.idealVertices where
  faces := {s | s.Nonempty ∧ ∃ t, ∀ v ∈ s, ∃ a, g.vertex t a = v}
  isRelLowerSet_faces := fun _ ⟨hs, t, ht⟩ =>
    ⟨hs, fun _ h hn => ⟨hn, t, fun v hv => ht v (h hv)⟩⟩
  singleton_mem := fun ⟨_, p, hp⟩ =>
    ⟨Finset.singleton_nonempty _, p.1, fun _ hv =>
      ⟨p.2, hp.trans (by rw [Finset.mem_singleton.mp hv])⟩⟩

end Published2.GluingComplex
