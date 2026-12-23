/-
Flips of ideal triangulations: one arc is replaced by another.
-/
import Canon.Surface.IdealTriangulation.Moves

/-!
# Flips of ideal triangulations

An ideal triangulation of a surface with marked points is changed by a flip when one of its
arcs is taken away and a different arc is put in its place, so that the arcs again form an ideal
triangulation.  Here the two triangulations are ideal triangulations of the surface without its
marked points whose edges carry labels in the same set, and the relation is stated for them.

## Main definitions

* `Surface.IdealTriangulation.IsFlip T T' e`: the triangulation `T'` has the edges of `T` other
  than the arc `e`, and a different arc in the place of `e`.
-/

namespace Surface

namespace IdealTriangulation

variable {F F' E : Type*} {S : Type*} [TopologicalSpace S]

/-- The ideal triangulation `T'` is obtained from `T` by a *flip* at the edge `e`.

The edge `e` is an arc of `T`: it is not a boundary edge.  Every other edge of `T` is the edge
of `T'` with the same label, and the edge of `T'` labelled `e` is a different arc.  Arcs are
compared up to isotopy, and the last condition says that `T'` is not `T` moved by an isotopy:
no homeomorphism of the surface isotopic to the identity carries each edge of `T` onto the edge
of `T'` with the same label (`Surface.IdealTriangulation.IsIsotopic`).  So `T'` is `T` with
the arc `e` deleted and another arc inserted in its place.

The faces of the two triangulations may be indexed by different sets, and no relation is asked
between the faces of `T'` and those of `T`.

See more: fomin-shapiro-thurston-triangulated-surfaces p.9
Convention: the arcs of a triangulation are its edges that are not boundary edges, as the source's arcs do not lie in the boundary; the new arc keeps the label of the old one; it is different from the old one up to isotopy, which is said for the two triangulations with their labels, the other edges being the same. -/
def IsFlip (T : IdealTriangulation S F E) (T' : IdealTriangulation S F' E) (e : E) : Prop :=
  ¬ T.IsBoundaryEdge e ∧ (∀ e', e' ≠ e → T'.edgeSet e' = T.edgeSet e') ∧
    ¬ T.IsIsotopic T' (Equiv.refl E)

end IdealTriangulation

end Surface
