/-
Strict angle structures on ideal triangulations.
-/
import Canon.TuraevViro.GluedTetrahedra
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Strict angle structures

An angle structure gives dihedral angles to the edges of the tetrahedra of a triangulation, equal
on opposite edges, so that the tetrahedra are Euclidean at their vertices and nothing is left over
around the edges.  It is strict when every angle lies strictly between `0` and `π`.

## Main definitions

* `SpineCalculus.StrictAngleStructure`: strict angle structures.
-/

open TuraevViro

noncomputable section

namespace SpineCalculus

open Classical in
/-- A **strict angle structure** on the triangulation `T`: it assigns to each edge `s` of each
tetrahedron `t` an angle in the open interval `(0, π)`, such that opposite edges of a tetrahedron
get equal values, the three values at each vertex of a tetrahedron sum to `π`, and the values
around each edge of `T`, that is over the edges of tetrahedra that form it, sum to `2π`.

See more: ghrs-1-efficient-triangulations p.9
Convention: the angles are put on the edges, equal on opposite ones, as the source's dual view of its values on quadrilateral types allows (the quadrilateral type disjoint from two opposite edges has their common value); meant for ideal triangulations, the conditions being read for every gluing. -/
@[ext]
structure StrictAngleStructure {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) where
  /-- The angle at each edge of each tetrahedron. -/
  angle : T.Tet → TetEdge → ℝ
  /-- The angles lie strictly between `0` and `π`. -/
  angle_mem : ∀ t s, angle t s ∈ Set.Ioo 0 Real.pi
  /-- Opposite edges of a tetrahedron have equal angles. -/
  angle_opposite : ∀ t s s', Disjoint s.1 s'.1 → angle t s = angle t s'
  /-- The angles at a vertex of a tetrahedron sum to `π`. -/
  sum_vertex : ∀ t (a : Fin 4), ∑ s : TetEdge with a ∈ s.1, angle t s = Real.pi
  /-- The angles around an edge of the triangulation sum to `2π`. -/
  sum_edge : ∀ e : T.Edge, ∑ t, ∑ s : TetEdge with T.edge t s = e, angle t s = 2 * Real.pi

end SpineCalculus

end
