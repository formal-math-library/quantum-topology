/-
The arcs of a link diagram, its Wirtinger presentation and labellings of its arcs by group elements.
-/
import Canon.Diagram.Basic
import Mathlib.GroupTheory.PresentedGroup

/-!
# The Wirtinger presentation

The undercrossings cut a link diagram into arcs. The link group has the arcs as generators and one
relation for each crossing: conjugation by the arc that passes over takes the arc that arrives at
the undercrossing to the arc that leaves it. The generator of an arc is the meridian which runs from
a base point above the diagram once around the arc in the positive direction.

## Main definitions

* `Published3.Wirtinger.Arc D`: the arcs of the diagram `D`.
* `Published3.Wirtinger.relator o d`: the Wirtinger relator of a crossing, for the orientation `o`.
* `Published3.Wirtinger.relators D o`: the relators of all crossings.
* `Published3.Wirtinger.LinkGroup D o`: the group presented by the arcs and the relators.
* `Published3.Wirtinger.meridian o a`: the generator of the arc `a`.
* `Published3.Wirtinger.IsLabelling o x`: the elements `x a` of a group, one for each arc `a`,
  satisfy the Wirtinger relations.
-/

open Diagram

namespace Published3.Wirtinger

variable {D : PD}

/-- Two darts lie on one arc when one is reached from the other by following edges and passing
across crossings on the overcrossing strand, any number of times. -/
def arcSetoid (D : PD) : Setoid D.Dart :=
  Relation.EqvGen.setoid fun d e => e = D.edge d ∨ D.isOver d = true ∧ e = D.opp d

/-- The arcs of a link diagram: the pieces into which its strands are cut at the undercrossings.  At
the crossings inside an arc the arc passes over.

See more: purcell-hyperbolic-knot-theory p.328
Convention: an arc is given by the ends of strands on it; a component that passes under nowhere, such as one without crossings, is a single closed arc. -/
def Arc (D : PD) : Type := Quotient (arcSetoid D) ⊕ Fin D.loops

/-- The arc through a dart. -/
def arcOf (d : D.Dart) : Arc D := Sum.inl (Quotient.mk (arcSetoid D) d)

/-- The arc that is the `k`-th component without crossings. -/
def loopArc (k : Fin D.loops) : Arc D := Sum.inr k

/-- The Wirtinger relator `g_j g_i^ε g_k⁻¹ g_i^(-ε)` of a crossing of sign `ε`. The crossing is
given by the dart `d` at which the strand arrives that passes under: the arc `j` ends there, the arc
`k` begins on the other side, and the arc `i` passes over.

See more: purcell-hyperbolic-knot-theory p.329
Convention: `j` is the arc that arrives at the undercrossing and `k` the one that leaves it, so g_k = g_i^(-ε) g_j g_i^ε; this holds for positive meridians from a base point above, composed from left to right; for other darts `d` the expression has no meaning. -/
def relator (o : D.Orientation) (d : D.Dart) : FreeGroup (Arc D) :=
  FreeGroup.of (arcOf d) * FreeGroup.of (arcOf (D.rot d)) ^ D.sign o d.1 *
    (FreeGroup.of (arcOf (D.opp d)))⁻¹ * FreeGroup.of (arcOf (D.rot d)) ^ (-D.sign o d.1)

/-- The Wirtinger relators of an oriented link diagram, one for each crossing.

See more: purcell-hyperbolic-knot-theory p.329 -/
def relators (D : PD) (o : D.Orientation) : Set (FreeGroup (Arc D)) :=
  {r | ∃ d : D.Dart, D.isOver d = false ∧ o.out d = false ∧ relator o d = r}

/-- The link group of an oriented link diagram, by its Wirtinger presentation: the generators are
the arcs, and every crossing gives a relator.

See more: purcell-hyperbolic-knot-theory p.329 -/
def LinkGroup (D : PD) (o : D.Orientation) : Type := PresentedGroup (relators D o)
deriving Group

/-- The generator of an arc in the link group, the meridian of the arc.

See more: purcell-hyperbolic-knot-theory p.328 -/
def meridian (o : D.Orientation) (a : Arc D) : LinkGroup D o := PresentedGroup.of a

/-- The elements `x a` of a group, one for each arc `a` of an oriented link diagram, form a
Wirtinger labelling when they satisfy the relation of every crossing: if the arc `j` arrives at the
undercrossing, the arc `k` leaves it and the arc `i` passes over, then `x_j x_i^ε = x_i^ε x_k`,
where `ε` is the sign of the crossing.

See more: piergallini-bobtcheva-four-dimensional-2 p.39 -/
def IsLabelling {G : Type*} [Group G] (o : D.Orientation) (x : Arc D → G) : Prop :=
  ∀ d : D.Dart, D.isOver d = false → o.out d = false →
    x (arcOf d) * x (arcOf (D.rot d)) ^ D.sign o d.1 =
      x (arcOf (D.rot d)) ^ D.sign o d.1 * x (arcOf (D.opp d))

end Published3.Wirtinger
