/-
Oriented triangulations given by face pairings of tetrahedra.
-/
import Canon.Topology.PiecewiseLinear.PartialGluing
import Mathlib.GroupTheory.Perm.Sign

/-!
# Oriented gluings of tetrahedra

Glue finitely many tetrahedra along some of their faces.  If the gluing maps fit orientations of the
tetrahedra then the glued space, away from its vertices, is an oriented 3-manifold with boundary.

* `Published3.IsOrientedGluing G`: the gluing `G` is oriented.
-/

namespace Published3

/-- The gluing `G` of tetrahedra is **oriented**: every tetrahedron has the orientation given by the
order `0, 1, 2, 3` of its vertices, and every face that is glued to another one is glued to it by a
map that reverses the orientations which the two faces get from their tetrahedra.  In terms of the
vertices, the permutations by which the faces are glued are odd.

See more: standard notion (W. Jaco and J. H. Rubinstein, 0-efficient triangulations of 3-manifolds)
Convention: faces may stay free, and two faces of one tetrahedron may be glued. To choose other orientations, renumber the vertices. -/
def IsOrientedGluing {n : ℕ} (G : PartialGluing n) : Prop :=
  ∀ f g σ, G.pairing f = some (g, σ) → Equiv.Perm.sign σ = -1

end Published3
