import Canon.GaussDiagram.Based
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Order.Interval.Finset.Fin

/-!
# Two conditions on the Gauss words of plane curves

A closed curve with `n` transverse double points passes each of them twice. The `2 n` passages in
their order along the curve, grouped into pairs, are its Gauss word. Not every Gauss word comes from
a curve in the plane. Gauss found that an even number of passages lies between the two passages of a
double point. If one also knows from which side the curve is crossed at each passage, there is a
stronger condition: a double point cuts the curve into two loops, and these cross each other as
often from the left as from the right.

## Main definitions

* `Published3.IsGaussPairing p`: the pairing `p` of the passages satisfies Gauss's condition.
* `Published3.GaussDiagram.IsBalanced D`: in the based Gauss diagram `D` the two loops at every
  crossing have intersection number zero.
-/

namespace Published3

/-- The map `p` is a pairing of the `2 n` passages of a closed curve through its `n` double points
that satisfies **Gauss's condition**: every passage belongs to the same double point as exactly one
other passage, and the positions of the two passages have different parity, so that an even number
of passages lies between them.

See more: standard textbooks
Convention: the passages are numbered from `0` along the curve; the last one is followed by the first. -/
def IsGaussPairing {n : ℕ} (p : Fin (2 * n) → Fin (2 * n)) : Prop :=
  (∀ i, p (p i) = i) ∧ ∀ i, (p i).val % 2 ≠ i.val % 2

instance {n : ℕ} (p : Fin (2 * n) → Fin (2 * n)) : Decidable (IsGaussPairing p) := by
  unfold IsGaussPairing
  infer_instance

namespace GaussDiagram

/-- The sign with which a curve is crossed at a passage of its based Gauss diagram: `1` if the other
branch crosses it from right to left, and `-1` if it does so from left to right. At a positive
crossing the lower branch crosses the upper one from right to left. -/
def crossedFrom (D : BasedGaussDiagram) (i : Fin (2 * D.arrows)) : ℤ :=
  if D.isHead i then -D.sign i else D.sign i

/-- The based Gauss diagram `D` is **balanced**: at every crossing the two loops into which the
crossing cuts the curve have algebraic intersection number zero. This number is the sum, over the
passages between the two passages of the crossing, of the signs with which the curve is crossed
there; a crossing of the loop with itself contributes twice, with opposite signs. The Gauss diagram
of a curve in the plane is balanced.

See more: standard textbooks
Convention: arrows point from the upper to the lower branch; for a passage `i` that is the second of its crossing the sum is empty, and the condition is that of the first passage. -/
def IsBalanced (D : BasedGaussDiagram) : Prop :=
  ∀ i, ∑ j ∈ Finset.Ioo i (D.partner i), crossedFrom D j = 0

instance (D : BasedGaussDiagram) : Decidable (IsBalanced D) := by
  unfold IsBalanced
  infer_instance

end GaussDiagram

end Published3
