/-
Dehn's presentation of the group of a knot, read off a diagram.
-/
import Canon.Diagram.Reduced
import Canon.Published3.LinkDiagram.Region
import Mathlib.GroupTheory.PresentedGroup

/-!
# Dehn's presentation of the knot group

The group of a knot has a presentation whose generators are the regions of a diagram.  The
generator of a region is the loop that starts at a base point above the diagram, goes down through
the region and comes back up through a fixed region, the base region.  The generator of the base
region is therefore trivial, and every crossing gives one relation between the four regions that
meet there.

## Main definitions

* `Published3.Dehn.relator d`: the relator of a crossing.
* `Published3.Dehn.relators D b`: all relators, for the base region `b`.
* `Published3.Dehn.KnotGroup hD b`: the group presented by the regions and the relators, for a
  connected diagram.
* `Published3.Dehn.generator hD b r`: the generator of the region `r`.
* `Published3.Dehn.meridian hD b d`: the meridian of the strand at the dart `d`.
-/

open Diagram

namespace Published3.Dehn

open LinkDiagram (Region regionAt)

variable {D : PD}

/-- The relator `x_p x_q⁻¹ x_r x_s⁻¹` of a crossing, whose four regions are `p`, `q`, `r`, `s` in
counterclockwise order.  The crossing is given by a dart `d` of its over strand, which separates the
region `p` on its right from the region `q` on its left.

See more: standard textbooks
Convention: the loop of a region goes down through it, starting from above; loops are composed from left to right, so `x_p x_q⁻¹` and `x_s x_r⁻¹` are both the meridian of the over strand; for a dart `d` of the under strand this is the relator of the changed crossing. -/
def relator (d : D.Dart) : FreeGroup (Region D) :=
  FreeGroup.of (regionAt D d) * (FreeGroup.of (regionAt D (D.rot d)))⁻¹ *
    FreeGroup.of (regionAt D (D.opp d)) * (FreeGroup.of (regionAt D (D.rot (D.opp d))))⁻¹

/-- The relators of Dehn's presentation with the base region `b`: the generator of the base region,
and the relators of the crossings.

See more: standard textbooks -/
def relators (D : PD) (b : Region D) : Set (FreeGroup (Region D)) :=
  {w | w = FreeGroup.of b ∨ ∃ d : D.Dart, D.isOver d = true ∧ relator d = w}

/-- The **Dehn presentation** of the group of a knot or link with a connected diagram `D`: the
generators are the regions of the diagram, the generator of the base region `b` is trivial, and
every crossing gives a relation between the four regions around it.

See more: standard textbooks
Convention: the diagram is connected, as every knot diagram is; a diagram in several pieces would need a base region in each of them. -/
def KnotGroup (_ : D.IsConnected) (b : Region D) : Type := PresentedGroup (relators D b)
deriving Group

variable (hD : D.IsConnected)

/-- The generator of a region `r` in the Dehn presentation: the loop that goes down through `r` and
comes back up through the base region `b`.

See more: standard textbooks -/
def generator (b r : Region D) : KnotGroup hD b := PresentedGroup.of r

/-- The **meridian** of the strand that leaves a crossing at the dart `d`: the quotient `x_p x_q⁻¹`
of the generators of the region `p` on the right and of the region `q` on the left of the strand.
It starts above the diagram and runs once around the strand.

See more: standard textbooks
Convention: the meridian is positive for the direction away from the crossing; for the other direction it is the inverse. -/
def meridian (b : Region D) (d : D.Dart) : KnotGroup hD b :=
  generator hD b (regionAt D d) * (generator hD b (regionAt D (D.rot d)))⁻¹

end Published3.Dehn
