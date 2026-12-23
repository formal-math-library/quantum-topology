/-
Plane diagrams of tangles: generic projections to the `(x, z)`-plane, their crossings and signs,
and isotopies of diagrams, after Khovanov, A functor-valued invariant of tangles, §3.1, and
Le–Murakami, §3.
-/
import Canon.Tangle.Isotopy

/-!
# Plane diagrams of tangles

A tangle in the box `[0, w] × [-1, 1] × [0, h]` is drawn by projecting it along the `y`-axis to
the `(x, z)`-plane.  When the projection is generic, the projected curve together with the
information which of the two branches is in front at each double point is the plane diagram of the
tangle.  In this file a diagram is recorded by a tangle in generic position: all notions below are
read off the projection and the order of the `y`-coordinates over the double points.

## Main definitions

* `TangleB.HasGenericProjection`: the projection has no cusps, no tangencies and no triple points.
* `TangleB.crossings`, `TangleB.IsPositiveCrossing`: the double points of the projection and their
  signs.
* `TangleB.DiagramIsotopic`: isotopy of plane diagrams.

The Reidemeister moves between diagrams are in `Canon.Tangle.DiagramMoves`.
-/

open Set

namespace TangleB

variable {m n : ℕ}

/-- The projection of `ℝ³` along the `y`-axis onto the `(x, z)`-plane. -/
def proj (p : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (p.1, p.2.2)

/-- The determinant of two vectors of the plane, positive when the second vector points to the
left of the first. -/
def det2 (u v : ℝ × ℝ) : ℝ :=
  u.1 * v.2 - u.2 * v.1

/-- The points of a tangle together with the velocity vector of the parametrisation at each of
them. -/
def jets (T : TangleB m n) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  {j | (∃ i, ∃ t ∈ Icc (0 : ℝ) 1, j = (T.arc i t, deriv (T.arc i) t)) ∨
    ∃ k t, j = (T.circle k t, deriv (T.circle k) t)}

/-- The projection of a tangle to the `(x, z)`-plane is generic: it has no cusps (the projected
velocity vanishes nowhere), no tangencies (two distinct points of the tangle over the same point of
the plane have linearly independent projected velocities) and no triple points (at most two points
of the tangle lie over any point of the plane).  A tangle with this property is in generic
position, and its projection, with the order of the `y`-coordinates at the double points, is a
plane diagram of it.

See more: khovanov-functor-valued-tangles p.27
See more: le-murakami-universal-vk p.6
-/
def HasGenericProjection (T : TangleB m n) : Prop :=
  (∀ j ∈ T.jets, proj j.2 ≠ 0) ∧
  (∀ j ∈ T.jets, ∀ j' ∈ T.jets, j.1 ≠ j'.1 → proj j.1 = proj j'.1 →
    det2 (proj j.2) (proj j'.2) ≠ 0) ∧
  ∀ p ∈ T.carrier, ∀ q ∈ T.carrier, ∀ r ∈ T.carrier,
    proj p = proj q → proj q = proj r → p = q ∨ q = r ∨ p = r

/-- The crossings of the plane diagram of a tangle: the points of the `(x, z)`-plane over which
lie two distinct points of the tangle.  For a tangle in generic position
(`TangleB.HasGenericProjection`) these are the transversal double points of the projection, each
with exactly two points of the tangle over it.

See more: khovanov-functor-valued-tangles p.29
See more: cdm-vassiliev-book p.21
Convention: the set is defined for every tangle, as the multiple points of its projection; for a tangle in generic position these are the transversal double points, the crossings of the source; otherwise the set also contains the points of tangency and the triple points of the projection.
-/
def crossings (T : TangleB m n) : Set (ℝ × ℝ) :=
  {c | ∃ p ∈ T.carrier, ∃ q ∈ T.carrier, p ≠ q ∧ proj p = c ∧ proj q = c}

/-- The point `p` of space lies in front of the point `q`: both lie over the same point of the
`(x, z)`-plane, and `p` has the smaller `y`-coordinate.  In a plane diagram the branch through `p`
is then drawn as passing over the branch through `q`. -/
def InFront (p q : ℝ × ℝ × ℝ) : Prop :=
  proj p = proj q ∧ p.2.1 < q.2.1

/-- The point `c` of the plane is a positive crossing of the diagram of `T`: a point of the tangle
over `c` lies in front of another one, and the projected velocity of the branch behind points to
the left of the projected velocity of the branch in front.  For a crossing of a tangle in generic
position that is not positive the velocity of the branch behind points to the right; such a
crossing is negative.  Equivalently, the velocity of one branch, the velocity of the other and the
vector from the second branch to the first form a positively oriented basis of `ℝ³`, whichever
branch is taken first.  For a tangle that is not in generic position several pairs of points of
the tangle may lie over `c`; the predicate then holds as soon as one of the pairs satisfies this
condition.

See more: cdm-vassiliev-book p.22
Convention: the diagram is seen from the side of negative `y`, with `x` to the right and `z` upwards, so the branch with the smaller `y`-coordinate passes over; a positive crossing is a right-handed one. Off generic position the predicate holds when some two branches over the point cross positively.
-/
def IsPositiveCrossing (T : TangleB m n) (c : ℝ × ℝ) : Prop :=
  ∃ j ∈ T.jets, ∃ j' ∈ T.jets, proj j.1 = c ∧ InFront j.1 j'.1 ∧
    0 < det2 (proj j.2) (proj j'.2)

/-- Two tangles in one box have isotopic plane diagrams: some smooth one-parameter family of
tangles in that box, all in generic position and with the same end points, starts at a tangle with
the same image as the first and arrives at a tangle with the same image as the second.
Parametrisations and orientations are disregarded.

Isotopy of diagrams takes place in one fixed strip of the plane and involves no rescaling.  The
choice of the width of the box does not matter: two diagrams are isotopic in a box exactly when
they are isotopic in a wider one.

See more: khovanov-functor-valued-tangles p.27
Convention: a plane diagram is recorded by a tangle in generic position that projects to it, and an isotopy of diagrams by a smooth family of such tangles with fixed end points, indexed by `ℝ` and run from 0 to 1; the source's one strip is read as one box, the same throughout the family, whose width is immaterial, and no rescaling takes part; parametrisations and orientations are disregarded.
-/
def DiagramIsotopic (T T' : TangleB m n) : Prop :=
  T.width = T'.width ∧ T.height = T'.height ∧
  ∃ F : ℝ → TangleB m n, IsSmoothFamily F ∧ HasFixedEnds F ∧ (∀ s, (F s).HasGenericProjection) ∧
    (F 0).width = T.width ∧ (F 0).height = T.height ∧
    (F 0).carrier = T.carrier ∧ (F 1).carrier = T'.carrier

end TangleB
