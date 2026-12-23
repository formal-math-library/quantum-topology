/-
Adjacent triangles of a triangulated surface.
-/
import Canon.Skein.QuantumTrace.ChekhovFock

/-!
# Adjacent triangles

A triangulated surface is glued from triangles along their sides.  Two triangles are adjacent when
they have an edge in common.

## Main definition

* `Published2.Triangulation.AreAdjacent Δ f g`: the triangles `f` and `g` of the triangulation `Δ`
  are adjacent.
-/

namespace Published2.Triangulation

/-- The triangles `f` and `g` of the triangulation `Δ` are **adjacent**: they are different and
share an edge.

See more: rowell-stong-wang-classification-mtc p.44 -/
def AreAdjacent (Δ : CombinatorialTriangulation) (f g : Δ.Face) : Prop :=
  f ≠ g ∧ ∃ i j, Δ.side f i = Δ.side g j

end Published2.Triangulation
