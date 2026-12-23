import Mathlib.Analysis.Complex.Circle

/-!
# The Klein bottle and its product with a circle

## Main definitions

* `Published2.KleinBottle.Space`: the Klein bottle, the quotient of the plane by a group of
  isometries.
* `Published2.KleinBottle.TimesCircle`: the product of the Klein bottle and a circle, a closed flat
  3-manifold.

The tests in `Canon.Published2.KleinBottle.Sanity` compare the Klein bottle with the closed
non-orientable surface of genus two and with the mapping torus of a reflection of the circle.
-/

noncomputable section

namespace Published2.KleinBottle

/-- The **Klein bottle**, as a topological space: the quotient of the plane by the group generated
by the isometries `f (x, y) = (1 + x, -y)` and `g (x, y) = (x, 1 + y)`.  That is, the points `p` and
`f p` of the plane give the same point of the Klein bottle, as do `p` and `g p`, and no further
points are identified than these identifications generate.

See more: clay-rolfsen-ordered-groups p.79 -/
def Space : Type :=
  Quot fun p q : ℝ × ℝ => q = (1 + p.1, -p.2) ∨ q = (p.1, 1 + p.2)
deriving TopologicalSpace

/-- The **product of the Klein bottle and a circle**, as a topological space with the product
topology.  It is one of the closed flat 3-manifolds.

See more: standard textbooks -/
def TimesCircle : Type :=
  Space × Circle
deriving TopologicalSpace

end Published2.KleinBottle

end
