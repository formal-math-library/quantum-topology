import Canon.AlgebraicTopology.TQFT.ChernSimons.Lattice.Classical
import Canon.Surface.IdealTriangulation

/-!
# The fat graph dual to an ideal triangulation

An ideal triangulation of a punctured surface has a dual graph: a vertex in every triangle, joined
to the vertices of the triangles on the other sides of its edges.  The orientation of the surface
makes it a fat graph, and the surface retracts onto it.

## Main definitions

* `Published2.FatGraph.ofTriangulation T hT`: the dual fat graph.
-/

noncomputable section

namespace Published2.FatGraph

variable {S : Type*} [TopologicalSpace S] {F E : Type*} (T : Surface.IdealTriangulation S F E)

/-- If no edge of an ideal triangulation lies in the boundary of the surface, then every side of a
triangle is glued to exactly one other side. -/
theorem existsUnique_side (hT : ∀ e, ¬ T.IsBoundaryEdge e) (p : F × Fin 3) :
    ∃! q : F × Fin 3, q ≠ p ∧ T.side q.1 q.2 = T.side p.1 p.2 := by
  have h := hT (T.side p.1 p.2)
  rw [Surface.IdealTriangulation.IsBoundaryEdge] at h
  obtain ⟨q, hq, hqp⟩ : ∃ q : F × Fin 3, T.side q.1 q.2 = T.side p.1 p.2 ∧ q ≠ p := by
    by_contra! H
    exact h ⟨p, rfl, H⟩
  refine ⟨q, ⟨hqp, hq⟩, fun r ⟨hrp, hr⟩ => ?_⟩
  rcases T.side_le_two p q r hq.symm (hq.trans hr.symm) with h | h | h
  exacts [absurd h.symm hqp, h.symm, absurd h.symm hrp]

/-- The **fat graph dual to an ideal triangulation** `T` of an oriented punctured surface without
boundary.  It has one vertex for each triangle and one edge for each edge of `T`, which joins the
vertices of the triangles on the two sides of that edge; it is a loop if both sides belong to one
triangle.  The cyclic order at a vertex is the one in which the sides follow each other around the
triangle.

The sides of the triangles are the oriented edges of the graph: the one of the side `k` of the
triangle `f` crosses this side and ends at the vertex of `f`.

See more: fock-goncharov-moduli-local-systems p.46 ; entries p.11229
Convention: surfaces without boundary, so the graph has no external edges. The sides of a triangle are numbered counterclockwise, so the clockwise successor of the side `k` is `k - 1`. The vertices of the triangulation are the marked points; there is one in each plaquette of the graph. -/
def ofTriangulation (hT : ∀ e, ¬ T.IsBoundaryEdge e) : FatGraph F (F × Fin 3) where
  reverse p := (existsUnique_side T hT p).choose
  reverse_reverse p := by
    have h := (existsUnique_side T hT p).choose_spec.1
    exact (existsUnique_side T hT _).unique (existsUnique_side T hT _).choose_spec.1
      ⟨h.1.symm, h.2.symm⟩
  reverse_ne p := (existsUnique_side T hT p).choose_spec.1.1
  target := Prod.fst
  next := Equiv.prodCongrRight fun _ => Equiv.subRight 1
  target_next _ := rfl
  sameCycle := by
    rintro ⟨f, k⟩ ⟨-, l⟩ rfl
    fin_cases k <;> fin_cases l <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨-1, rfl⟩
  finite_links := have := T.finite_faces; inferInstance
  finite_vertices := T.finite_faces
  marked := Set.univ
  marked_face _ := Iff.rfl
  markedVertices := ∅
  target_ne_markedVertices := fun _ _ h => h.elim

end Published2.FatGraph
