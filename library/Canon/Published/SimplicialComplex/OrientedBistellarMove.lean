/-
Bistellar moves of oriented simplicial complexes of dimension three.
-/
import Canon.Topology.PiecewiseLinear.Triangulated

/-!
# Bistellar moves of oriented 3-dimensional complexes

A bistellar move (Pachner move) of a closed or singular 3-manifold removes a ball that is a part of
the boundary of the 4-simplex and glues in the complementary part.  When the manifold is oriented,
the new manifold is oriented too: the tetrahedra outside the ball keep their orientation, and the
new ones are oriented so that they fit them.  The state sums of oriented 3-manifolds are shown to be
invariant under these moves.

## Main definitions

* `Published.SimplicialComplex.IsOrientedBistellarMove`: one oriented complex arises from another by
  a bistellar move.
-/

namespace Published.SimplicialComplex

variable {V : Type*} [DecidableEq V]

/-- The complex `L` with the orientation `Q` arises from the complex `K` with the orientation `P` by
one bistellar move of dimension three: a move on five vertices replaces a part of `K`, a ball, by
the complementary ball in the boundary of the 4-simplex on these vertices, and the orientation is
carried over.  Orientations are given by the positively ordered tetrahedra
(`PreAbstractSimplicialComplex.IsOrientation`).

A tetrahedron outside the ball keeps its orientation.  A tetrahedron of the old ball and one of the
new ball have a triangle in common, which lies on the common boundary of the two balls, and they
induce the same orientation on it: if a positively ordered old tetrahedron has one vertex replaced
and becomes a new one, this is positively ordered too.  On a singular 3-manifold this follows from
the rest, because there is a tetrahedron on the other side of the triangle.

See more: barrett-westbury-pl-invariants p.17
Convention: the source moves oriented closed and singular 3-manifolds; here `K` is any oriented complex of dimension at most three, so it may have a boundary. -/
structure IsOrientedBistellarMove (K : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V))
    (L : PreAbstractSimplicialComplex V) (Q : Set (Fin 4 → V)) : Prop where
  /-- The second complex arises from the first one by a bistellar move on five vertices. -/
  isBistellarMove : K.IsBistellarMoveOfDim 3 L
  /-- The first complex is oriented by `P`. -/
  isOrientation_left : K.IsOrientation P
  /-- The second complex is oriented by `Q`. -/
  isOrientation_right : L.IsOrientation Q
  /-- The tetrahedra that both complexes have keep their orientation. -/
  mem_iff_of_common : ∀ v : Fin 4 → V, Finset.univ.image v ∈ K.faces →
    Finset.univ.image v ∈ L.faces → (v ∈ P ↔ v ∈ Q)
  /-- A removed tetrahedron and a new one induce the same orientation on their common triangle. -/
  mem_iff_of_exchange : ∀ (v w : Fin 4 → V) (i : Fin 4), Finset.univ.image v ∈ K.faces \ L.faces →
    Finset.univ.image w ∈ L.faces \ K.faces → (∀ j ≠ i, v j = w j) → (v ∈ P ↔ w ∈ Q)

end Published.SimplicialComplex
