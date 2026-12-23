/-
The fat graph dual to an ideal triangulation, drawn on the triangulated surface.
-/
import Canon.Published2.FatGraph.Triangulation
import Canon.Published2.GraphRealization.Thickening

/-!
# The dual fat graph on the surface

The fat graph dual to an ideal triangulation determines a surface, on which it is a spine.  This
surface is the triangulated one: there is a homeomorphism between the two that makes the graph dual
to the triangulation.

## Main definition

* `Published2.FatGraph.IsDualPosition h`: the homeomorphism `h` puts the graph in dual position.
-/

open unitInterval

namespace Published2.FatGraph

/-- The homeomorphism `h` from the surface of the fat graph dual to the ideal triangulation `T` onto
the triangulated surface `S` puts the graph in *dual position*: on `S`, each vertex of the graph
lies inside its triangle, and each edge of the graph meets the edges of `T` in a single point, which
lies on the edge dual to it.

See more: fock-goncharov-moduli-local-systems p.46
See more: fock-goncharov-moduli-local-systems p.130
Convention: surfaces without boundary. -/
structure IsDualPosition {S : Type*} [TopologicalSpace S] {F E : Type*}
    {T : Surface.IdealTriangulation S F E} {hT : ∀ e, ¬ T.IsBoundaryEdge e}
    (h : Thickening (ofTriangulation T hT) ≃ₜ S) : Prop where
  /-- The vertex of a triangle lies inside this triangle. -/
  vertex_mem (f : F) : h (spine _ (Graph.Realization.vertex _ f)) ∈ T.faceSet f \ ⋃ e, T.edgeSet e
  /-- An edge of the graph crosses only its dual edge, and it does so once. -/
  exists_crossing (p : F × Fin 3) : ∃ t₀ : I, ∀ (t : I) (e : E),
    h (spine _ (Graph.Realization.edgePoint _ p t)) ∈ T.edgeSet e ↔ t = t₀ ∧ e = T.side p.1 p.2

end Published2.FatGraph
