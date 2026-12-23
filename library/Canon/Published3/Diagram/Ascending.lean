/-
Ascending link diagrams and the ascending state of a diagram with base points.
-/
import Canon.Diagram.Component
import Mathlib.Data.List.Iterate

/-!
# Ascending link diagrams

Put an order on the components of an oriented link diagram and choose a base point on each.  Run
through the components in this order, each of them once around from its base point.  Every
crossing is passed twice, and the diagram is ascending when the first of the two passages is always
the one below.  Such a diagram draws an unlink: the link can be lifted so that it rises steadily
along this walk.  Every diagram becomes ascending when some of its crossings are changed, and the
base points determine which.

## Main definitions

* `Published3.IsBasePoints D o l`: the list `l` gives ordered base points on an oriented diagram.
* `Published3.IsAscending D o l`: the oriented diagram is ascending for the base points `l`.
* `Published3.ascendingState D l`: the diagram with those crossings changed at which the first
  passage is the one above.
-/

namespace Published3

open Diagram

/-- The list `l` gives **ordered base points** on the oriented link diagram `(D, o)`: points on the
strands between the crossings such that each component of the link that passes through a crossing
contains exactly one of them.  A base point is recorded by the dart at which its arc leaves a
crossing.

See more: standard textbooks
Convention: the components are ordered by the order of the list; a component without crossings gets no base point. -/
def IsBasePoints (D : PD) (o : D.Orientation) (l : List D.Dart) : Prop :=
  (∀ d ∈ l, o.out d = true) ∧ (l.map D.componentOf).Nodup ∧
    ∀ d, D.componentOf d ∈ l.map D.componentOf

instance (D : PD) (o : D.Orientation) (l : List D.Dart) : Decidable (IsBasePoints D o l) := by
  unfold IsBasePoints
  infer_instance

/-- The passages of the strands through the crossings, in the order in which they are met on
running through the components in turn, each from its base point.  A passage is recorded by the
dart at which it arrives at the crossing. -/
def passages (D : PD) (l : List D.Dart) : List D.Dart :=
  (l.flatMap fun d =>
    List.iterate (fun a => D.edge (D.opp a)) (D.edge d) (Fintype.card D.Dart)).eraseDups

/-- The first of the two passages through the crossing `c`. -/
def firstPassage (D : PD) (l : List D.Dart) (c : D.Crossing) : Option D.Dart :=
  (passages D l).find? fun a => a.1 = c

/-- The oriented link diagram `(D, o)` is **ascending** for the ordered base points `l`: on running
through the components in turn, each from its base point along its direction, every crossing is met
for the first time on the strand that passes below.

Original citation: Lickorish, An Introduction to Knot Theory.
See more: standard notion (Chmutov and Polyak, Elementary combinatorics of the HOMFLYPT polynomial,
arXiv:0810.4105, §1 (links, descending); ascending knot case: arXiv:2504.01254, Definition 2.2;
Kauffman, An Extended Bracket Polynomial for Virtual Knots and Links, arXiv:0712.2546; Goodman and
Hauschild, Affine Birman–Wenzl–Murakami algebras and tangles in the solid torus, arXiv:math/0411155,
Definition 5.4)
Convention: the base points and the order of the components are given, and a component passes over those before it in the list. -/
def IsAscending (D : PD) (o : D.Orientation) (l : List D.Dart) : Prop :=
  IsBasePoints D o l ∧ ∀ c, ∀ a ∈ firstPassage D l c, D.isOver a = false

instance (D : PD) (o : D.Orientation) (l : List D.Dart) : Decidable (IsAscending D o l) := by
  unfold IsAscending
  infer_instance

/-- The **ascending state** of a link diagram with ordered base points `l`: the diagram with the
same projection in which, at every crossing, the strand that is met second passes over the other.
So the crossings at which the first passage is the one above are changed, and the others are kept.

See more: bbrp-algebraic-presentation-4 p.50
Convention: the base points and the order of the components are given, and a component passes over those before it in the list; the directions of the components are those in which the base points leave their crossings; a crossing that none of these components reaches is kept. -/
def ascendingState (D : PD) (l : List D.Dart) : PD :=
  { D with
    isOver := fun d => D.isOver d ^^ (firstPassage D l d.1).any D.isOver
    isOver_rot := fun c i => by rw [D.isOver_rot c i, Bool.not_xor] }

end Published3
