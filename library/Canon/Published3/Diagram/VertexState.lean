import Canon.Diagram.Basic

/-!
# States of the vertex model of the Jones polynomial

The vertex model computes the Jones polynomial of a link from a diagram, as a sum over the labels
`±` of the segments of the diagram.  A label is a charge that flows along the segment, in one of
its two directions.  Charge is neither made nor lost at a crossing, a maximum or a minimum.

## Main definitions

* `Published3.IsVertexState D σ`: the directions `σ` of the arcs of the link diagram `D` are a
  state of the vertex model.
-/

namespace Published3

/-- The directions `σ` of the arcs between the crossings of a link diagram are a **state of the
vertex model**: along each arc a positive charge flows in one of the two directions, so that it
leaves the crossing at one end of the arc and arrives at the other, and as much charge leaves a
crossing as arrives there, at two of its four ends each.  The value `σ d` tells whether the charge
leaves the crossing at the end `d`.

See more: gaiotto-witten-knot-invariants-four p.70
See more: gaiotto-witten-knot-invariants-four p.68
Convention: a negative charge flowing up is a positive one flowing down: the labels of an arc agree with one direction of it; labellings not conserving charge, of weight 0 in the source, are no states; strands may exchange charges in both ways, also that of weight 0; components without crossings are left out. -/
def IsVertexState (D : Diagram.PD) (σ : D.Dart → Bool) : Prop :=
  (∀ d, σ (D.edge d) = !σ d) ∧ ∀ c, (Finset.univ.filter fun i : ZMod 4 => σ (c, i)).card = 2

instance (D : Diagram.PD) (σ : D.Dart → Bool) : Decidable (IsVertexState D σ) := by
  unfold IsVertexState
  infer_instance

end Published3
