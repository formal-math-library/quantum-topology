import Canon.Topology.Knot.Khovanov.Diagram
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Gauss diagrams on several circles and virtual links

A Gauss diagram on several circles is stored by its arrows, their signs, the permutation that
steps from each arrow end to the next one along its oriented circle, and the number of circles
that carry no end.  The Reidemeister moves are read on such diagrams, and a virtual link is a
class of diagrams under these moves.

## Main definitions

* `LinkGaussDiagram`: Gauss diagrams on several circles, with numbered arrows.
* `LinkGaussDiagram.numCircles`: the number of circles.
* `LinkGaussDiagram.Adjacent`, `LinkGaussDiagram.IsDeletion`, `LinkGaussDiagram.IsTriangle`:
  the ingredients of the Reidemeister moves.
* `LinkGaussDiagram.Move`: a renumbering of the arrows or one Reidemeister move.
* `VirtualLink`: the classes of Gauss diagrams under the moves.
-/

open Function Set

/-- A Gauss diagram on several oriented circles, up to orientation-preserving homeomorphisms of
the circles, with its arrows numbered.  There are `m` arrows; `(a, false)` is the tail of the
arrow `a` and `(a, true)` is its head, so the `2 * m` ends are distinct.  The permutation `next`
sends each end to the end that comes after it on its oriented circle: the cycles of `next`, fixed
points included, are the circles that carry an end, each with the cyclic order of its ends.
`sign a` is the sign of the arrow `a`, and `free` is the number of circles that carry no end.
The circles are not numbered, since a homeomorphism of the circles may permute them, and there may
be none at all (`m = 0` and `free = 0`), where the source has at least one.  The arrows are
numbered: two diagrams that differ by a renumbering of the arrows, which is `IsDeletion` of the
empty set, stand for the same Gauss diagram.

See more: goussarov-polyak-viro-virtual p.7
See more: goussarov-polyak-viro-virtual p.1
See more: goussarov-polyak-viro-virtual p.2 -/
structure LinkGaussDiagram where
  m : ℕ
  next : Equiv.Perm (Fin m × Bool)
  sign : Fin m → ℤˣ
  free : ℕ

namespace LinkGaussDiagram

variable (A : LinkGaussDiagram)

/-- The number of circles of a Gauss diagram: the circles that carry an arrow end, which are the
cycles of `next` on the set of ends, a fixed point being a circle with a single end, together with
the `free` circles that carry none.

See more: goussarov-polyak-viro-virtual p.7
See more: goussarov-polyak-viro-virtual p.1
See more: goussarov-polyak-viro-virtual p.2 -/
noncomputable def numCircles : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid A.next)) + A.free

/-- Two arrow ends are adjacent: one of them comes right after the other on its circle, so that
an arc of the circle joins them and contains no further end.

See more: goussarov-polyak-viro-virtual p.4
See more: goussarov-polyak-viro-virtual p.7 -/
def Adjacent (p q : Fin A.m × Bool) : Prop := A.next p = q ∨ A.next q = p

/-- `B` is the Gauss diagram that is left when the arrows in `S` are deleted from `A`.  The arrows
of `B` are numbered, through `e`, by the arrows of `A` outside `S`, and have the same signs.  The
end after an end `p` in `B` is the first end after `p` on its circle in `A` that belongs to no
arrow in `S`.  The diagram `B` has as many circles as `A`, so a circle that loses all its ends
stays as a circle without ends.  For `S = ∅` this says that `B` is `A` with its arrows renumbered.

See more: goussarov-polyak-viro-virtual p.4
See more: goussarov-polyak-viro-virtual p.7 -/
def IsDeletion (S : Finset (Fin A.m)) (B : LinkGaussDiagram) : Prop :=
  ∃ e : Fin B.m ↪ Fin A.m, range e = ↑Sᶜ ∧ (∀ a, B.sign a = A.sign (e a)) ∧
    (∀ p q, B.next p = q ↔ ∃ k > 0, (A.next ^ k) (Prod.map e id p) = Prod.map e id q ∧
      ∀ j, 0 < j → j < k → ((A.next ^ j) (Prod.map e id p)).1 ∈ S) ∧
    B.numCircles = A.numCircles

/-- The three arrows and three arcs of a third Reidemeister move in a Gauss diagram.  Three
strands `0`, `1`, `2` (top, middle, bottom) cross in pairs.  The arrow `x k` belongs to the crossing
of the two strands other than `k`, and points from the strand with the smaller number to the one
with the larger: the strand `0` carries two tails, the strand `1` a head and a tail, the strand `2`
two heads.  On the strand `i` the two ends are adjacent: if `f i = 1` the end of the arrow towards
the strand `i + 1` comes right before the end of the arrow towards the strand `i + 2`, and if
`f i = -1` right after it.  The three arrows are distinct.  The signs obey the rule of three
strands of a diagram in the plane: the numbers `-sign (x 2) * f 0 * f 1`, `-sign (x 0) * f 1 * f 2`
and `sign (x 1) * f 2 * f 0` are equal.  The orders on the three arcs are recorded by `f`, and
the eight versions of the move are the eight choices of the signs of the three arrows, each with
the two opposite choices of `f` that the sign rule then allows, one before the move and one after
it.

See more: goussarov-polyak-viro-virtual p.4
See more: goussarov-polyak-viro-virtual p.7 -/
def IsTriangle (x : Fin 3 → Fin A.m) (f : Fin 3 → ℤˣ) : Prop :=
  let e : Fin 3 → Fin 3 → Fin A.m × Bool := fun i j => (x (-(i + j)), decide (j < i))
  let q : Fin 3 → ℤˣ := fun i =>
    A.sign (x (-(i + (i + 1)))) * (if i < i + 1 then 1 else -1) * f i * -f (i + 1)
  (∀ i, (f i = 1 → A.next (e i (i + 1)) = e i (i + 2)) ∧
    (f i = -1 → A.next (e i (i + 2)) = e i (i + 1))) ∧ Injective x ∧ q 0 = q 1 ∧ q 1 = q 2

/-- One step between Gauss diagrams, from `A` to `B`: `B` is `A` with its arrows renumbered; or
`B` is `A` without one arrow whose two ends are adjacent (first move); or `B` is `A` without two
arrows of opposite signs whose tails are adjacent and whose heads are adjacent (second move); or
`A` has the three arrows and arcs of a third move and `B` is `A` with the two ends exchanged on
each of the three arcs, all signs kept (third move). -/
def Move (B : LinkGaussDiagram) : Prop :=
  A.IsDeletion ∅ B ∨ (∃ a, A.Adjacent (a, false) (a, true) ∧ A.IsDeletion {a} B) ∨
    (∃ a b, a ≠ b ∧ A.sign b = -A.sign a ∧ A.Adjacent (a, false) (b, false) ∧
      A.Adjacent (a, true) (b, true) ∧ A.IsDeletion {a, b} B) ∨
    ∃ x f, A.IsTriangle x f ∧
      let e : Fin 3 → Fin 3 → Fin A.m × Bool := fun i j => (x (-(i + j)), decide (j < i))
      let τ := Equiv.swap (e 0 1) (e 0 2) * Equiv.swap (e 1 2) (e 1 0) *
        Equiv.swap (e 2 0) (e 2 1)
      B = ⟨A.m, τ * A.next * τ⁻¹, A.sign, A.free⟩

/-- `A` is a Gauss diagram of the plane diagram `D`: the ends of the arrows are placed, by `t`,
on the preimages of the crossings, the tail of each arrow on the upper branch and its head on the
lower branch of one crossing, whose sign is the sign of the arrow; `next` steps to the following
preimage along the component; and `free` counts the components without crossings. -/
def IsGaussDiagramOf (D : Khovanov.PlaneDiagram) : Prop :=
  ∃ t : Fin A.m × Bool → Fin D.n × ℝ, Injective t ∧ (∀ p, (t p).2 ∈ Ico (0 : ℝ) 1) ∧
    (∀ i, ∀ s ∈ Ico (0 : ℝ) 1, (D.toFun i s).1 ∈ D.crossings ↔ (i, s) ∈ range t) ∧
    (∀ a, ∃ y, D.IsCrossing y (t (a, false)).1 (t (a, false)).2 (t (a, true)).1 (t (a, true)).2 ∧
      D.crossingSign (t (a, false)).1 (t (a, false)).2 (t (a, true)).1 (t (a, true)).2 =
        SignType.sign (A.sign a : ℤ)) ∧
    (∀ p, (t (A.next p)).1 = (t p).1 ∧ ∃ k : ℤ, (t p).2 < (t (A.next p)).2 + k ∧
      ∀ r ∈ Ioo (t p).2 ((t (A.next p)).2 + k), (D.toFun (t p).1 r).1 ∉ D.crossings) ∧
    A.free = {i | ∀ p, (t p).1 ≠ i}.ncard

end LinkGaussDiagram

/-- A virtual link: a class of Gauss diagrams on several circles under the equivalence relation
that the renumberings of arrows and the three Reidemeister moves on Gauss diagrams generate, the
moves being applied in either direction.  The number of circles is not fixed in advance and may
be zero, which gives the empty virtual link; it is the same for all diagrams of one class.

See more: goussarov-polyak-viro-virtual p.7
See more: goussarov-polyak-viro-virtual p.4 -/
def VirtualLink : Type := Quot LinkGaussDiagram.Move

/-- The virtual link `V` is the class of a Gauss diagram of the plane diagram `D`.

See more: standard textbooks -/
def VirtualLink.IsOfPlaneDiagram (V : VirtualLink) (D : Khovanov.PlaneDiagram) : Prop :=
  ∃ A : LinkGaussDiagram, A.IsGaussDiagramOf D ∧ Quot.mk _ A = V
