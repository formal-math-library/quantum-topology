/-
Ideal triangulations by glued tetrahedra.
-/
import Canon.TuraevViro.GluedTetrahedra

/-!
# Ideal triangulations

A triangulation by glued tetrahedra may have some of the vertices of its tetrahedra cut off.  It
is an ideal triangulation when all of them are: the space is glued from truncated tetrahedra, the
triangulation has no vertices, and its edges are the classes of the edges of the tetrahedra, the
edges of the truncation triangles not being counted.  The source takes the space to be a
3-manifold; for truncated tetrahedra this says that no edge is glued to itself with its two ends
exchanged, since the midpoint of such an edge would have a cone on a projective plane as its
neighbourhood.

## Main definitions

* `TuraevViro.GluedTetrahedra.HasReversedEdge T`: some edge is glued to itself with its ends
  exchanged.
* `TuraevViro.GluedTetrahedra.IsIdeal T`: the triangulation `T` is an ideal triangulation.
-/

namespace TuraevViro

namespace GluedTetrahedra

/-- One gluing step on the directed edges of the tetrahedra: if the face `f` has sides `(t, a)`
and `(t', a')` and the edge of `t` from `b` to `c` lies in the side opposite to `a`, it is glued to
the edge of `t'` from `perm f b` to `perm f c`. -/
def DirectedEdgeStep {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)
    (x y : T.Tet × Fin 4 × Fin 4) : Prop :=
  ∃ f : T.Face, x.1 = (T.side (f, false)).1 ∧ x.2.1 ≠ (T.side (f, false)).2 ∧
    x.2.2 ≠ (T.side (f, false)).2 ∧
    y = ((T.side (f, true)).1, T.perm f x.2.1, T.perm f x.2.2)

/-- Some edge of a tetrahedron is glued, by a chain of the gluings of the faces, to itself with
its two ends exchanged.  With every vertex cut off, the space obtained by the gluing is a
3-manifold with boundary exactly when there is no such edge. -/
def HasReversedEdge {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) : Prop :=
  ∃ (t : T.Tet) (b c : Fin 4), b ≠ c ∧
    Relation.EqvGen T.DirectedEdgeStep (t, b, c) (t, c, b)

/-- The triangulation `T` of `M` by glued tetrahedra is an ideal triangulation: every vertex of
every tetrahedron is ideal, that is, cut off.  So `M` is glued from finitely many truncated
tetrahedra, whose sides are identified in pairs by the affine maps given by the gluing
permutations of the vertices; `T` has no vertices, and its edges are the classes of the edges of
the tetrahedra.  And no edge is glued to itself with its ends exchanged, so that the space glued
is a 3-manifold, as the source requires of `M`.

See more: detcherry-kalfagianni-yang-tv-volume p.9
Convention: the gluing, with the homeomorphism of its space onto `M`, is the datum of `GluedTetrahedra`; that `M` is a 3-manifold with boundary is expressed by the absence of a reversed edge; the empty triangulation is admitted, and a non-empty boundary of `M` is not asked. -/
def IsIdeal {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) : Prop :=
  (∀ (t : T.Tet) (a : Fin 4), T.ideal t a) ∧ ¬ T.HasReversedEdge

end GluedTetrahedra

end TuraevViro
