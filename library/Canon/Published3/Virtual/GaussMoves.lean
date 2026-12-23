import Canon.Topology.Knot.Virtual.Link

/-!
# Isomorphisms of Gauss diagrams and the single Reidemeister moves

Gauss diagrams on several oriented circles are considered up to orientation-preserving
homeomorphisms of the circles.  This file names that relation, the diagram without arrows, and
each of the three Reidemeister moves on Gauss diagrams.  The first two moves are read in the
direction that deletes arrows; the third move is its own inverse.

## Main definitions

* `Published3.GaussDiagram.IsIso`: two Gauss diagrams differ by a homeomorphism of the circles.
* `Published3.GaussDiagram.circles`: the Gauss diagram of `n` circles without arrows.
* `Published3.GaussDiagram.IsFirstMove`, `Published3.GaussDiagram.IsSecondMove`,
  `Published3.GaussDiagram.IsThirdMove`: the three moves.
-/

namespace Published3.GaussDiagram

/-- The Gauss diagrams `A` and `B` are isomorphic: an orientation-preserving homeomorphism between
the unions of their circles carries the arrows of `A` to those of `B`, tails to tails and heads to
heads, and keeps the signs.  Of such a homeomorphism the bijection `σ` between the arrows is left:
it carries the end that comes after an end `p` on its oriented circle in `A` to the end that comes
after the image of `p` in `B`.  The circles without ends only have to be equally many.

See more: goussarov-polyak-viro-virtual p.2
See more: goussarov-polyak-viro-virtual p.7
See more: goussarov-polyak-viro-virtual p.1
See more: goussarov-polyak-viro-virtual p.2 -/
def IsIso (A B : LinkGaussDiagram) : Prop :=
  ∃ σ : Fin A.m ≃ Fin B.m, (∀ a, B.sign (σ a) = A.sign a) ∧
    (∀ p, B.next (Prod.map σ id p) = Prod.map σ id (A.next p)) ∧ A.free = B.free

/-- The trivial Gauss diagram on `n` circles: `n` oriented circles without arrows, the Gauss
diagram of `n` closed curves in the plane that have no crossing.

See more: standard textbooks -/
def circles (n : ℕ) : LinkGaussDiagram where
  m := 0
  next := 1
  sign a := a.elim0
  free := n

/-- The first Reidemeister move on Gauss diagrams, from `A` to `B`: the diagram `B` is left when
one deletes from `A` an arrow, of any sign, whose tail and head are adjacent on a circle.

See more: goussarov-polyak-viro-virtual p.4
See more: goussarov-polyak-viro-virtual p.4
See more: goussarov-polyak-viro-virtual p.7
Convention: the move is read in the direction that deletes the arrow; the arrows of `B` may be numbered anew. -/
def IsFirstMove (A B : LinkGaussDiagram) : Prop :=
  ∃ a, A.Adjacent (a, false) (a, true) ∧ A.IsDeletion {a} B

/-- The second Reidemeister move on Gauss diagrams, from `A` to `B`: the diagram `B` is left when
one deletes from `A` two arrows of opposite signs whose tails are adjacent on a circle and whose
heads are adjacent on a circle.

See more: goussarov-polyak-viro-virtual p.4
See more: goussarov-polyak-viro-virtual p.4
See more: goussarov-polyak-viro-virtual p.7
Convention: the move is read in the direction that deletes the arrows; the arrows of `B` may be numbered anew. -/
def IsSecondMove (A B : LinkGaussDiagram) : Prop :=
  ∃ a b, a ≠ b ∧ A.sign a = -A.sign b ∧ A.Adjacent (a, false) (b, false) ∧
    A.Adjacent (a, true) (b, true) ∧ A.IsDeletion {a, b} B

/-- The exchange of arrow ends in a third move on the arrows `x 0`, `x 1`, `x 2`: the tails of
`x 1` and `x 2` on the top strand, the tail of `x 0` and the head of `x 2` on the middle strand, and
the heads of `x 0` and `x 1` on the bottom strand change places. -/
def exchange {m : ℕ} (x : Fin 3 → Fin m) : Equiv.Perm (Fin m × Bool) :=
  Equiv.swap (x 1, false) (x 2, false) * Equiv.swap (x 0, false) (x 2, true) *
    Equiv.swap (x 0, true) (x 1, true)

/-- The third Reidemeister move on Gauss diagrams, from `A` to `B`: the diagram `A` contains the
three arrows `x` and the three arcs of a triangle, with the signs and the orders of the ends that
three strands of a diagram in the plane give (`LinkGaussDiagram.IsTriangle`), and `B` is `A` with
the two ends on each of the three arcs exchanged, all arrows keeping their signs.

See more: goussarov-polyak-viro-virtual p.4
See more: goussarov-polyak-viro-virtual p.4
See more: goussarov-polyak-viro-virtual p.7
Convention: all eight oriented versions of the move are allowed; the arrows of `B` may be numbered anew. -/
def IsThirdMove (A B : LinkGaussDiagram) : Prop :=
  ∃ x f, A.IsTriangle x f ∧
    IsIso { A with next := exchange x * A.next * (exchange x)⁻¹ } B

end Published3.GaussDiagram
