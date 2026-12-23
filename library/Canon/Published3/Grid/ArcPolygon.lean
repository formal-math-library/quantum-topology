/-
Arc presentations, and the arc presentation of the link of a grid diagram.
-/
import Canon.Grid.Diagram
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.UnitInterval

/-!
# Arc presentations

The 3-sphere is the union of a circle, the binding, and of open discs that it bounds, the pages. A
link is in an arc presentation when it meets the binding in finitely many points and every page in
one arc or not at all.

A grid diagram gives an arc presentation of its link: every column gives a vertex on the binding and
every row gives an arc, in a page of its own, between two of these vertices.

## Main definitions

* `Published3.Grid.IsArcPresentation L`: the subset `L` of the 3-sphere is a link in an arc
  presentation.
* `Published3.Grid.arcPresentation G φ θ`: the arc presentation of the link of a grid diagram.
-/

namespace Published3.Grid

/-- The binding circle `w = 0` of the 3-sphere `|z|² + |w|² = 1`. -/
def bindingCircle : Set (Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
  {p | p.1 1 = 0}

/-- The page in the direction `θ`, an open disc that the binding circle bounds: the points of the
3-sphere `|z|² + |w|² = 1` at which `w` is a positive multiple of `θ`. -/
def page (θ : Circle) : Set (Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
  {p | ∃ r : ℝ, 0 < r ∧ p.1 1 = r * θ}

/-- The subset `L` of the 3-sphere is a link in an **arc presentation**: it meets the binding circle
in finitely many points, its vertices, and it meets every page either not at all or in one open arc,
which runs from a vertex to another one.

See more: lackenby-polynomial-reidemeister p.5
Convention: the 3-sphere, the join of two circles, is the unit sphere of ℂ², with the angles of the two coordinates; a link is the union of finitely many disjoint simple closed curves, and it may be empty. -/
structure IsArcPresentation (L : Set (Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)) : Prop where
  /-- The set is a link. -/
  isLink : ∃ (n : ℕ) (γ : C(Fin n × Circle, Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)),
    Function.Injective γ ∧ Set.range γ = L
  /-- There are finitely many vertices. -/
  finite_vertices : (L ∩ bindingCircle).Finite
  /-- The part in a page is empty or an open arc between two vertices. -/
  isArc (θ : Circle) : L ∩ page θ = ∅ ∨
    ∃ α : C(unitInterval, Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1), Function.Injective α ∧
      α 0 ∈ L ∩ bindingCircle ∧ α 1 ∈ L ∩ bindingCircle ∧ α '' Set.Ioo 0 1 = L ∩ page θ

/-- The **arc presentation** of the link of a rectangular diagram, the grid diagram `G`, in the
3-sphere with the coordinates `(φ, τ, θ)` of the join of two circles. Every column `c` gives a
vertex on the binding circle, at the angle `φ c`. Every row `r` gives an arc in the page at the
angle `θ r`, between the vertices of the columns of the `O` and of the `X` of this row. The arc
consists of two segments, from the vertices to the centre of the page, on which only `τ` varies.

See more: lackenby-polynomial-reidemeister p.5 ; lackenby-polynomial-reidemeister p.6
Convention: the 3-sphere is the unit sphere of ℂ², `φ` is the angle of the first and `θ` that of the second coordinate; the angles of the columns and of the rows increase, as in the diagram, between 0 and 2π. -/
def arcPresentation {n : ℕ} (G : Grid.Diagram n) (φ θ : Fin n ↪o Set.Ico (0 : ℝ) (2 * Real.pi)) :
    Set (Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
  {p | ∃ c r, (r = G.O c ∨ r = G.X c) ∧ (∃ a : ℝ, 0 ≤ a ∧ p.1 0 = a * Circle.exp (φ c)) ∧
    ∃ b : ℝ, 0 ≤ b ∧ p.1 1 = b * Circle.exp (θ r)}

end Published3.Grid
