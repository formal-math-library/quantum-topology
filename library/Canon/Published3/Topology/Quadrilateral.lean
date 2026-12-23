import Mathlib.Topology.Path

/-!
# Topological quadrilaterals

## Main definition

* `Published3.IsQuadrilateral s`: the four paths `s i` are the sides of a quadrilateral.
-/

namespace Published3

variable {X : Type*} [TopologicalSpace X]

/-- The paths `s 0, …, s 3`, each from the corner `p i` to the next corner, are the sides of a
**quadrilateral**: together they are a simple closed curve, which the four corners divide into the
four sides.  So each side is an arc, two sides that follow each other have only their common corner
in common, and opposite sides are disjoint.

See more: standard textbooks
Convention: the quadrilateral is given by its sides, with their parameters, in any topological space; in the plane its domain is the inside of the curve, and the corners may follow each other in either direction. -/
def IsQuadrilateral {p : Fin 4 → X} (s : ∀ i, Path (p i) (p (i + 1))) : Prop :=
  Set.InjOn (fun x : Fin 4 × unitInterval => s x.1 x.2) {x | x.2 < 1}

end Published3
