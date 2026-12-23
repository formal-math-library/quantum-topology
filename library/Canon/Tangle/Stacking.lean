/-
The product of two tangles by stacking, as a relation between tangles in boxes.
-/
import Canon.Tangle.Product

/-!
# Stacking of tangles

Two tangles in boxes of the same width can be stacked when the end points of the upper one on its
bottom face are the end points of the lower one on its top face.  Stacking joins arcs of the two
tangles into longer arcs or into closed curves, so the result has no preferred parametrisation,
and the product is a relation: a tangle `T` in the box of the total height is a product
`T₁ · T₂` when it consists of `T₂` in the lower part of its box and of `T₁`, moved up by the
height of `T₂`, in the upper part.

## Main definition

* `TangleB.IsStacking T₁ T₂ T`: the tangle `T` is a product `T₁ · T₂`, with `T₁` on top of `T₂`.
-/

namespace TangleB

/-- `IsStacking T₁ T₂ T`: the tangle `T` is a product `T₁ · T₂` of the tangles `T₁` and `T₂`,
obtained by stacking `T₁` on top of `T₂`.  The boxes of `T₁` and `T₂` have the same width, and the
box of `T` has this width and the sum of the two heights; the end points of `T₁` on its bottom
face, moved up by the height of `T₂`, are the end points of `T₂` on its top face, with the same
directions; and the oriented image of `T` is the union of the oriented image of `T₂` and of the
oriented image of `T₁` moved up by the height of `T₂`, so that `T` is `T₂` in the part of its box
below that height and `T₁`, moved up, in the part above it, with their orientations.  The
relation `TangleB.IsProduct` is given by the same conditions.

See more: le-triangular p.28
Convention: the product is a relation between parametrised tangles, not an operation; the tangle and its two parts are compared as oriented images, each point with its direction of travel, so that the parts meet with the same direction at the common end points and no corner is smoothed; the tangles carry no framing.
-/
def IsStacking {a₁ c₁ a₂ c₂ a c : ℕ} (T₁ : TangleB a₁ c₁) (T₂ : TangleB a₂ c₂) (T : TangleB a c) :
    Prop :=
  T₁.width = T₂.width ∧ T.width = T₂.width ∧ T.height = T₁.height + T₂.height ∧
    (∀ x v, ((x, 0, 0), v) ∈ T₁.orientedCarrier ↔ ((x, 0, T₂.height), v) ∈ T₂.orientedCarrier) ∧
    T.orientedCarrier =
      T₂.orientedCarrier ∪ (fun q => (q.1 + (0, 0, T₂.height), q.2)) '' T₁.orientedCarrier

end TangleB
