/-
Flyping circles of link diagrams and the tangles that they cut off.
-/
import Canon.Diagram.Flype
import Canon.Tangle.PlanarDiagram

/-!
# Flyping circles

A flype of a link diagram on the sphere takes place along a flyping circle: a circle that passes
through one crossing of the diagram and meets the diagram in two further points, which lie on its
edges.  The circle has a disc on either side, and cuts the diagram into two tangles with four ends,
one in each disc.  This file gives the circle with one of its sides as an object of its own, over
the description of the circle by darts that the flypes of `Canon.Diagram.Flype` use, and the tangle
on that side.

## Main definitions

* `Published3.FlypingCircle D`: the flyping circles of the link diagram `D`, with one of the two
  sides chosen.
* `Published3.FlypingCircle.IsTangle γ T`: the tangle diagram `T` is the part of the diagram on the
  chosen side of the flyping circle `γ`.
-/

namespace Published3

open Diagram

/-- A **flyping circle** of the link diagram `D` on the sphere, together with one of its two sides.
The circle meets the diagram transversally in three points, exactly one of which is a crossing, and
so it cuts the diagram into two tangles.

The circle is recorded by what it meets.  It passes through `crossing` from the corner in front of
the dart `(crossing, corner + 3)` to the corner in front of the dart `(crossing, corner + 1)`, and
then crosses the edge of the dart `first` and the edge of the dart `second`, each from the right of
the dart to its left.  The darts `(crossing, corner + 1)` and `(crossing, corner + 2)` point to the
chosen side, and `inside` is the set of the crossings on that side.

See more: kindred-geometric-flyping p.6
Convention: up to isotopies of the sphere that keep the diagram in place, with a chosen side; it may cross one edge twice; of a diagram in several pieces only circles whose three points lie on one piece are recorded (all, if connected); a piece off the circle lies on one of its sides, as `inside` says. -/
structure FlypingCircle (D : PD) where
  /-- The crossing through which the circle passes. -/
  crossing : D.Crossing
  /-- The corner at which the circle leaves the crossing. -/
  corner : ZMod 4
  /-- The first edge that the circle crosses, by one of its darts. -/
  first : D.Dart
  /-- The second edge that the circle crosses, by one of its darts. -/
  second : D.Dart
  /-- The crossings on the chosen side of the circle. -/
  inside : Finset D.Crossing
  /-- The circle runs through three faces of the diagram and closes up. -/
  isFlypingCircle : D.IsFlypingCircle crossing corner first second
  /-- Apart from the three points on the circle, every edge stays on one side. -/
  isFlypeTangle : D.IsFlypeTangle crossing corner first second inside

namespace FlypingCircle

variable {D : PD} (γ : FlypingCircle D)

/-- The dart `d` as an end of an arc in the disc on the chosen side of the flyping circle `γ`.  The
strands that leave the crossing of the circle towards this side start in the disc at its end points
on the left: the dart `corner + 1` is the one at the bottom, the dart `corner + 2` the one on top.
Any other dart is kept. -/
def arcStart (d : D.Dart) : D.Dart ⊕ (Fin 2 ⊕ Fin 2) :=
  if d = (γ.crossing, γ.corner + 1) then .inr (.inl 0)
  else if d = (γ.crossing, γ.corner + 2) then .inr (.inr 0)
  else .inl d

/-- The end of the arc that starts at the dart `d`, in the disc on the chosen side of the flyping
circle `γ`.  The edge of `first` leaves the disc at the end point on the right at the bottom, the
edge of `second` at the one on the right on top, and any other edge ends at its second dart. -/
def arcEnd (d : D.Dart) : D.Dart ⊕ (Fin 2 ⊕ Fin 2) :=
  if d = γ.first then .inr (.inl 1)
  else if d = γ.second then .inr (.inr 1)
  else γ.arcStart (D.edge d)

/-- The arcs of the diagram in the disc on the chosen side of the flyping circle `γ`: the map that
exchanges the two ends of each arc.  If the circle crosses one edge twice and the ends of this edge
lie on the other side, a piece of it runs through the disc and joins the two end points on the
right. -/
def arc : D.Dart ⊕ (Fin 2 ⊕ Fin 2) → D.Dart ⊕ (Fin 2 ⊕ Fin 2)
  | .inl d => γ.arcEnd d
  | .inr (.inl 0) => γ.arcEnd (γ.crossing, γ.corner + 1)
  | .inr (.inr 0) => γ.arcEnd (γ.crossing, γ.corner + 2)
  | .inr (.inl 1) =>
    if D.flypeSide γ.crossing γ.corner γ.inside γ.first then γ.arcStart γ.first else .inr (.inr 1)
  | .inr (.inr 1) =>
    if D.flypeSide γ.crossing γ.corner γ.inside γ.second then γ.arcStart γ.second
    else .inr (.inl 1)

/-- The tangle diagram `T` with four ends is the part of the link diagram `D` on the chosen side of
the flyping circle `γ`: one of the two tangles into which the circle cuts the diagram.  Its
crossings are the crossings of `D` on this side, with the same strands in front, and its arcs are
the edges of `D` on this side and the pieces of the edges that the circle cuts.  The crossing of
the circle lies on the left of the tangle.

See more: kindred-geometric-flyping p.6
Convention: the disc is drawn as a strip with the crossing of the circle on its left, `corner + 1` at the bottom; the tangle is given by any of its codes; the code of `D` does not say on which side a component without crossings lies, so any number of them may belong to the tangle. -/
def IsTangle (T : TangleB.PD 2 2) : Prop :=
  ∃ (e : T.Crossing ≃ {c // c ∈ γ.inside}) (r : T.Crossing → ZMod 4),
    (∀ d, Sum.map (fun x => ((e x.1 : D.Crossing), x.2 + r x.1)) id (T.edge d) =
      γ.arc (Sum.map (fun x => ((e x.1 : D.Crossing), x.2 + r x.1)) id d)) ∧
    (∀ x, T.isOver x = D.isOver (e x.1, x.2 + r x.1)) ∧
    T.loops ≤ D.loops

instance (T : TangleB.PD 2 2) : Decidable (γ.IsTangle T) :=
  inferInstanceAs (Decidable (∃ _ _, _))

end FlypingCircle

end Published3
