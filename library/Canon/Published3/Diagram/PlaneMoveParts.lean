/-
The parts of the Reidemeister moves on plane diagrams of links.
-/
import Canon.Diagram.PlaneIsotopy
import Canon.Diagram.PlaneMoves

/-!
# The parts of the Reidemeister moves on plane diagrams

The Reidemeister moves on plane diagrams of links are defined in `Canon.Diagram.PlaneMoves` as
relations that hold in both directions.  This file names what they are made of: the crossings of
two arcs of a diagram and of an arc with itself, the change of a diagram inside a disc, and the
second move and the framed first move in the direction that adds crossings.  It also names the
third moves whose three crossings have one sign, and the equivalence relation of the framed
Reidemeister theorem on diagrams without directions.

## Main definitions

* `Published3.PlaneDiagram.mutualCrossings`, `Published3.PlaneDiagram.selfCrossings`: the crossings
  of two arcs of a diagram, and of an arc with itself, as pairs of parameters.
* `Published3.PlaneDiagram.IsLocalChange`: two diagrams differ only inside a disc.
* `Published3.PlaneDiagram.AddsBigon`, `Published3.PlaneDiagram.AddsCurlPair`: the second move and
  the framed first move, in the direction that adds two crossings.
* `Published3.PlaneDiagram.IsEqualSignOmega3`: a third move with three crossings of one sign.
* `Published3.PlaneDiagram.UnorientedFramedReidemeisterEquivalent`: framed Reidemeister equivalence
  of diagrams without directions.
-/

namespace Published3

namespace PlaneDiagram

open Diagram.PlaneDiagram

variable {n : ℕ}

/-- The **crossings of two arcs** of the link diagram `D`: the arc of the `i`-th component with
parameters in `[a, b]` and the arc of the `j`-th component with parameters in `[a', b']`.  A
crossing is given by the parameter `s` of the first arc and the parameter `t` of the second at
which they pass through it: `(i, s)` and `(j, t)` are two distinct points of the parameter circles
with the same image in the plane.

See more: cdm-vassiliev-book p.21
Convention: a crossing is given by its parameters on the two arcs, that on the first arc coming first. -/
def mutualCrossings (D : Diagram.PlaneDiagram n) (i : Fin n) (a b : ℝ) (j : Fin n) (a' b' : ℝ) :
    Set (ℝ × ℝ) :=
  {p | p ∈ D.arcMeet i a b j a' b' ∧ ¬ Diagram.SameParam i j p.1 p.2}

/-- The **self-crossings of an arc** of the link diagram `D`: the crossings at which the arc of the
`i`-th component with parameters in `[a, b]` meets itself.  A self-crossing is given by the two
parameters `s < t` at which the arc passes through it.

See more: cdm-vassiliev-book p.21
Convention: a self-crossing is given by its two parameters on the arc, in increasing order. -/
def selfCrossings (D : Diagram.PlaneDiagram n) (i : Fin n) (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | p ∈ mutualCrossings D i a b i a b ∧ p.1 < p.2}

/-- The link diagrams `D` and `D'` **differ by a local change** in the closed disc with centre `c`
and radius `r > 0`: outside the open disc they agree, as directed curves and in the choice of the
upper branches.  The points of the parameter circles that are mapped into the closed disc, and
those that are mapped into the open disc, are the same for both diagrams, so the part of `D` in the
disc is replaced by another one that runs through the same arcs of the circles and has the same
ends on the boundary of the disc.

See more: standard textbooks
Convention: the disc is a round disc; the diagrams are parametrized, so the numbering and the directions of the strands are kept. -/
def IsLocalChange (D D' : Diagram.PlaneDiagram n) (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : Prop :=
  0 < r ∧ ∃ C O : Fin n → ℝ → Prop, ChangedInDisc D D' c r C O

/-- The link diagram `D'` arises from `D` by a **second Reidemeister move that adds two crossings**.
There is a closed disc outside of which the diagrams agree and in which each of them consists of
the same two arcs, none of which crosses itself.  The arcs of `D` are disjoint; in `D'` one of them
has been pushed across the other, so that they cross at exactly two points, and the same arc passes
over at both.

See more: cdm-vassiliev-book p.21
See more: khovanov-functor-valued-tangles p.40
See more: khovanov-functor-valued-tangles p.29
Convention: the disc is a round disc; the diagrams are parametrized, so the numbering and the directions of the strands are kept. -/
def AddsBigon (D D' : Diagram.PlaneDiagram n) : Prop :=
  ∃ c r i j a b a' b' p q, Diagram.PlaneDiagram.AddsBigon D D' c r i j a b a' b' p q

/-- The link diagram `D'` arises from `D` by a **framed first Reidemeister move that adds two
curls**.  There is a closed disc outside of which the diagrams agree and in which each of them
consists of the same single arc.  The arc of `D` does not cross itself; that of `D'` carries two
curls, one after the other, whose crossings have opposite signs and whose loops turn the same way.

See more: cdm-vassiliev-book p.33
Convention: the two loops turn the same way, so both curls lie on the same side of the strand; the disc is a round disc. -/
def AddsCurlPair (D D' : Diagram.PlaneDiagram n) : Prop :=
  ∃ c r i a b p q, AddsTwoCurls D D' c r i a b p q

/-- The link diagrams `D` and `D'` differ by an **oriented third Reidemeister move whose three
crossings have the same sign**: the crossing of the top and the middle strand, that of the top and
the bottom strand, and that of the middle and the bottom strand are all positive or all negative.

See more: cdm-vassiliev-book p.21
Convention: the strands are directed by the parametrization; a crossing is positive when the tangent of its lower branch points to the left of that of its upper branch. -/
def IsEqualSignOmega3 (D D' : Diagram.PlaneDiagram n) : Prop :=
  ∃ s : Bool, D.IsOrientedMove (.inr (.inr (s, s, s))) D'

/-- The link diagrams `D` and `D'`, both taken **without the directions** of their curves, are
**framed Reidemeister equivalent**: one can be transformed into the other by a finite sequence of
isotopies of the plane, framed first moves `FΩ₁`, and second and third moves `Ω₂`, `Ω₃`, each move
being applied in either direction.  The isotopies may carry a curve onto a curve of the other
diagram in either direction.

See more: cdm-vassiliev-book p.33
Convention: a diagram without directions is given by the same curves with any choice of directions; a move keeps the directions, while an isotopy may reverse any of the curves. -/
def UnorientedFramedReidemeisterEquivalent (D D' : Diagram.PlaneDiagram n) : Prop :=
  Relation.EqvGen
    (fun E E' : Diagram.PlaneDiagram n => E.UnorientedPlaneIsotopic E' ∨ E.IsFOmega1 E' ∨
      E.IsOmega2 E' ∨ E.IsOmega3 E') D D'

end PlaneDiagram

end Published3
