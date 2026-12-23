/-
The combinatorial map of two transverse families of circles on an oriented surface.
-/
import Canon.Published2.CurveMap
import Canon.Published2.Heegaard.Diagram
import Canon.Surface.Torus

/-!
# The combinatorial map of given circles

Two transverse families of circles on an oriented surface form a graph, whose vertices are the
crossings.  The ways to leave a crossing along one of its two circles are the darts of a
combinatorial map: its rotation is the quarter turn at a crossing, and the other end of an edge is
found by following a circle to the next crossing.

## Main definition

* `Published2.CurveMap.Drawing M o α β`: the combinatorial map `M` is that of the circles `α`, `β`.
-/

namespace Published2.CurveMap

open Set
open scoped Manifold ContDiff

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {ι κ D V A F : Type*} [Finite D]

/-- A *drawing* of the combinatorial map `M` as two transverse families of circles `α i`, `β j` on a
surface with the orientation `o`.  It shows that `M` is **the combinatorial map of the circles**,
that is, of the graph that they form: the rotation is the quarter turn at a crossing, the flip
follows a circle to the next crossing, and the edges are coloured by the two families.

The darts of `M` are the ways to leave a crossing along one of its two circles.  The dart `d` runs
along the circle `circle d` from the parameter `start d`, and the parameter moves counterclockwise
on the unit circle if `sign d = 1` and clockwise if `sign d = -1`.  The dart `M.rot d` leaves the
same crossing along the other circle, a quarter turn further counterclockwise.  The dart `M.flip d`
starts at the next crossing on the way of `d` and leads back.

See more: standard textbooks
Convention: circles without crossings do not appear in the map, and its faces are the regions between the circles when these regions are discs. -/
structure Drawing [T2Space S] [IsManifold J ∞ S] [Finite ι] [Finite κ] (M : CurveMap D V A F)
    (o : Manifold.Orientation J S) (α : ι → Circle → S) (β : κ → Circle → S) where
  /-- The surface with these circles is a Heegaard diagram; `rot` makes them transverse. -/
  isSuturedDiagram : Heegaard.IsSuturedDiagram o α β
  /-- The circle along which a dart runs. -/
  circle : D → ι ⊕ κ
  /-- The parameter at which it starts. -/
  start : D → Circle
  /-- The direction in which the parameter moves. -/
  sign : D → ℤˣ
  /-- Different darts differ in circle, start or direction. -/
  injective : Function.Injective fun d => (circle d, start d, sign d)
  /-- At every crossing darts start in both directions of both circles. -/
  exists_dart : ∀ i j s t, α i s = β j t → ∀ ε,
    (∃ d, circle d = .inl i ∧ start d = s ∧ sign d = ε) ∧
      ∃ d, circle d = .inr j ∧ start d = t ∧ sign d = ε
  /-- The directions of a dart and of the next one form a positive basis of the tangent plane. -/
  rot : ∀ d, Manifold.intersectionSign Surface.circleOrientation Surface.circleOrientation o
    (Sum.elim α β (circle d)) (Sum.elim α β (circle (M.rot d))) (start d) (start (M.rot d)) =
      sign d * sign (M.rot d)
  /-- The other end of an edge is the first crossing on the way along the circle. -/
  flip : ∀ d, ∃ θ > 0, circle (M.flip d) = circle d ∧
    start (M.flip d) = start d * Circle.exp (sign d * θ) ∧ sign (M.flip d) = -sign d ∧
      ∀ u ∈ Ioo 0 θ, ∀ d', circle d' = circle d → start d' ≠ start d * Circle.exp (sign d * u)
  /-- The circles `α i` carry the edges of the first family. -/
  isLeft_circle : ∀ d, (circle d).isLeft ↔ M.edge d ∈ M.first

end Published2.CurveMap
