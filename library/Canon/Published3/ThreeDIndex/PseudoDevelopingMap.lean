/-
Pseudo-developing maps of ideal triangulations.
-/
import Canon.Lemmas.Hyperbolic.SphereMoebiusAction
import Canon.Published3.ThreeDIndex.DevelopingData

/-!
# Pseudo-developing maps

## Main definition

* `Published3.PseudoDevelopingMap`: pseudo-developing maps of an oriented ideal triangulation.
-/

namespace Published3

open TuraevViro
open scoped MatrixGroups

attribute [local instance] Hyperbolic.sphereMoebiusAction

/-- A **pseudo-developing map** of the oriented ideal triangulation `T`: developing data in the
sphere at infinity of hyperbolic three-space, with holonomy in `PSL(2, ℂ)`, for which the lift of
every tetrahedron is an ideal tetrahedron, with four different vertices. The shape parameters of
these tetrahedra are the moduli of the triangulation.

See more: baseilhac-benedetti-classical-quantum-dilogarithmic p.33
Convention: the map is given by its values on the vertices, being straight on the tetrahedra, which may be flat or negatively oriented. -/
structure PseudoDevelopingMap {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) extends
    DevelopingData T PSL(2, ℂ) (OnePoint ℂ) where
  /-- The triangulation is ideal and oriented. -/
  isOrientedIdeal : T.IsOrientedIdeal
  /-- The vertices of each tetrahedron are different. -/
  injective_vertex : ∀ t, Function.Injective (vertex t)

end Published3
