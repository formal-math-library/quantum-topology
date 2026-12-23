/-
The half-twisted bands that Seifert's algorithm attaches at the crossings.
-/
import Canon.Knot.StateSurface

/-!
# Half-twisted bands

Seifert's algorithm smooths every crossing of an oriented diagram, caps the resulting circles by
discs and puts a band with one half twist back at each crossing.  The band joins the two arcs of
the smoothing, and its free edges are the two strands of the link.

## Main definition

* `Published3.IsHalfTwistedBand φ a b S B`: the set `B` is a half-twisted band at the crossing seen
  through the window `φ`, whose strands have the heights `a` and `b`, with its ends on the circles
  `S` of the smoothed diagram.
-/

namespace Published3

open Set Diagram
open Diagram.PlaneDiagram (lift square)

/-- The set `B` is a **half-twisted band** at a crossing of an oriented link.

The crossing is seen from above through the window `φ`, a closed topological square in the plane.
Its two strands lie over the diagonals, over `φ (y, y)` at the height `a y` and over `φ (-y, y)` at
the height `b y`, and both run upwards.

The band is a closed disc over the window, the image of a square.  Two opposite sides, the free
edges, are the two strands.  The other two sides, the ends, lie in the plane, one in the right and
one in the left half of the window, and on the union `S` of the circles of the smoothed diagram: they
are the arcs of the smoothing along the directions, which the band joins.

See more: kindred-simple-proof-crowell p.3
Convention: a topological band, not asked to be smooth; the plane of the diagram has height zero; either strand may be the upper one, which decides the sense of the half twist. -/
def IsHalfTwistedBand (φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin 2))) (B : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ContinuousOn φ square ∧ InjOn φ square ∧
    ∃ β : ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
      ContinuousOn β square ∧ InjOn β square ∧ β '' square = B ∧
        (∀ p ∈ B, vertProj p ∈ φ '' square) ∧
        β '' (Icc (-1) 1 ×ˢ {1}) = (fun y => lift (φ (y, y)) (a y)) '' Icc (-1) 1 ∧
        β '' (Icc (-1) 1 ×ˢ {-1}) = (fun y => lift (φ (-y, y)) (b y)) '' Icc (-1) 1 ∧
        (∀ y ∈ Icc (-1 : ℝ) 1, ∃ p ∈ square, 0 < p.1 ∧ φ p ∈ S ∧ β (1, y) = lift (φ p) 0) ∧
        ∀ y ∈ Icc (-1 : ℝ) 1, ∃ p ∈ square, p.1 < 0 ∧ φ p ∈ S ∧ β (-1, y) = lift (φ p) 0

end Published3
