/-
Smooth plane drawings of graphs with a rotation system.
-/
import Canon.CombinatorialMap.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Topology.Connected.PathConnected

/-!
# Plane drawings of graphs with a rotation system

A plane graph is a graph together with an embedding in the plane: its vertices are distinct points
and its edges are arcs that meet only at their ends.  The counterclockwise order in which the edges
leave a vertex is a rotation system, so a drawing of a combinatorial map is an embedding of its
graph which realises the rotation of the map.

## Main definitions

* `Published3.CombinatorialMap.PlaneDrawing M`: the smooth plane drawings of the combinatorial map
  `M`.
* `Published3.CombinatorialMap.PlaneDrawing.IsGenericImmersion`: the drawing consists of smooth
  closed curves that cross each other at the vertices.
-/

namespace Published3

open scoped unitInterval

/-- The direction, as an angle, in which an arc of the plane leaves its initial point. -/
noncomputable def initialDirection {x y : ℂ} (γ : Path x y) : Real.Angle :=
  Complex.arg (derivWithin γ.extend I 0)

namespace CombinatorialMap

variable {D V E F : Type*} [Finite D]

/-- A **smooth plane drawing** of the combinatorial map `M`: an embedding of its graph in the plane
that realises its rotation.

The vertices are drawn as distinct points of the complex plane, and the edge of a dart `d` as an
arc from the vertex of `d` to the vertex at its other end; the two darts of an edge run along one
arc in opposite directions.  An inner point of an arc lies on no other arc, is met only once by its
own arc and is not a vertex.  The arcs are continuously differentiable with nonvanishing velocity,
and different darts leave their vertex in different directions: turning counterclockwise around the
vertex from the dart `d`, the first dart that one meets is `M.rot d`.

See more: garoufalidis-le-nahm-sums p.5
See more: dfkls-jones-polynomial-graphs p.3
Convention: the plane is ℂ with its standard orientation, for which `M.rot` turns counterclockwise; the embedding is smooth, with edges that leave each vertex in different directions. -/
structure PlaneDrawing (M : CombinatorialMapB D V E F) where
  /-- The points that represent the vertices. -/
  point : V → ℂ
  /-- The arc along the edge of a dart, from the vertex of the dart to the other end. -/
  arc : ∀ d : D, Path (point (M.vert d)) (point (M.vert (M.flip d)))
  /-- Different vertices are different points. -/
  point_injective : Function.Injective point
  /-- The two darts of an edge run along one arc in opposite directions. -/
  arc_flip : ∀ d t, arc (M.flip d) t = arc d (σ t)
  /-- An inner point of an arc is met only there. -/
  eq_or_eq_flip : ∀ d d' (s t : I), s ≠ 0 → s ≠ 1 → arc d s = arc d' t →
    (d' = d ∧ t = s) ∨ (d' = M.flip d ∧ t = σ s)
  /-- The arcs are continuously differentiable. -/
  contDiffOn : ∀ d, ContDiffOn ℝ 1 (arc d).extend I
  /-- The velocity of an arc vanishes nowhere. -/
  derivWithin_ne_zero : ∀ d, ∀ t ∈ I, derivWithin (arc d).extend I t ≠ 0
  /-- Different darts leave their vertex in different directions. -/
  eq_of_initialDirection_eq : ∀ d d', M.vert d' = M.vert d →
    initialDirection (arc d') = initialDirection (arc d) → d' = d
  /-- The darts leave each vertex in the counterclockwise order given by the rotation. -/
  sbtw_rot : ∀ d d', M.vert d' = M.vert d → d' ≠ d → d' ≠ M.rot d →
    sbtw (initialDirection (arc d)) (initialDirection (arc (M.rot d))) (initialDirection (arc d'))

/-- The curves of the plane drawing `P` are a **generic immersion** of circles into the plane: they
have no corners, and their only multiple points are transverse double points, the vertices.  A curve
that passes through a vertex leaves it along the dart opposite to the one along which it came, the
second one in the cyclic order.  So the darts `d` and `M.rot (M.rot d)` have to leave their vertex
in opposite directions; it follows that every vertex has exactly four darts.

See more: goussarov-polyak-viro-virtual p.1
Convention: the immersion is continuously differentiable when the curves are run through with unit speed, and each of its circles passes through a double point. -/
def PlaneDrawing.IsGenericImmersion {M : CombinatorialMapB D V E F} (P : PlaneDrawing M) : Prop :=
  ∀ d, initialDirection (P.arc (M.rot (M.rot d))) = initialDirection (P.arc d) + Real.pi

end CombinatorialMap

end Published3
