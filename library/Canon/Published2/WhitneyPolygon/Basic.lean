/-
Whitney polygons between subsets of a topological space, and their homotopy classes.
-/
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Homotopy.Basic

/-!
# Whitney polygons

A polygon with `m + 1` sides is the closed unit disk of the complex plane with `m + 1` marked
points on its boundary, the vertices, labelled in clockwise order.  They cut the circle into
`m + 1` arcs, the sides, which are numbered clockwise from `0` to `m`, starting at the vertex of
index `0`.  For subsets `T_0, …, T_m` of a space a Whitney polygon is a continuous map of the disk
into the space that carries every side into the subset of the same number.

## Main definitions

* `Published2.PolygonVertices m`: the positions of the `m + 1` vertices on the unit circle.
* `Published2.IsWhitneyPolygon P T x y u`: the map `u` is a Whitney polygon for the subsets `T`
  which connects the points `x_1, …, x_m` and `y`.
* `Published2.PolygonClass P T x y`: the set `π₂(x_1, …, x_m, y)` of homotopy classes of Whitney
  polygons.
-/

namespace Published2

/-- The *vertices of a polygon with `m + 1` sides* on the unit circle: the polygon is the closed
unit disk with `m + 1` marked boundary points, labelled in clockwise order.  The vertex of index
`j` is `exp (i θ_j)`, where `θ_0 > θ_1 > ⋯ > θ_m > θ_{m+1} = θ_0 - 2π`, so that going once around
the circle clockwise from the vertex of index `0` one meets the others in their order and comes
back to it.  The side of index `j` is the arc from the vertex of index `j` clockwise to the next.

See more: ozsvath-szabo-holomorphic-disks p.73 ; ozsvath-szabo-branched-double-covers p.21
Convention: any number of sides, from one on, for the four of p. 73; the positions are given by angles, and adding one multiple of `2π` to all of them changes nothing but the names of the points. -/
structure PolygonVertices (m : ℕ) where
  /-- The angles of the vertices, the first one being repeated after a full turn. -/
  angle : Fin (m + 2) → ℝ
  /-- The vertices follow one another clockwise. -/
  strictAnti_angle : StrictAnti angle
  /-- After a full turn one is back at the first vertex. -/
  angle_last : angle (Fin.last (m + 1)) = angle 0 - 2 * Real.pi

variable {X : Type*} [TopologicalSpace X] {m : ℕ}

/-- The continuous map `u` of the closed unit disk into `X` is a *Whitney polygon with `m + 1`
sides*, in the polygon with the vertices `P`, for the subsets `T_0, …, T_m` of `X`, and it connects
the points `x_1, …, x_m` and `y`: it carries the side of index `j` into `T_j` for every `j`, the
vertex between the sides of indices `i - 1` and `i` to `x_i`, for `i = 1, …, m`, and the vertex
between the last side and the first to `y`.

For two subsets this is a Whitney disk, for three a Whitney triangle.

See more: ozsvath-szabo-branched-double-covers p.21
Convention: the standard polygon is the closed unit disk with given vertices on its boundary, sides numbered clockwise, as for triangles and rectangles in Ozsváth–Szabó; `X` is any topological space and the `T_j` any subsets, for tori in a symmetric product; `x i` with `i` from `0` is the source's `x_{i+1}`. -/
def IsWhitneyPolygon (P : PolygonVertices m) (T : Fin (m + 1) → Set X) (x : Fin m → X) (y : X)
    (u : C(Metric.closedBall (0 : ℂ) 1, X)) : Prop :=
  (∀ z : Metric.closedBall (0 : ℂ) 1, (z : ℂ) = Complex.exp (P.angle 0 * Complex.I) → u z = y) ∧
    (∀ (i : Fin m) (z : Metric.closedBall (0 : ℂ) 1),
      (z : ℂ) = Complex.exp (P.angle i.succ.castSucc * Complex.I) → u z = x i) ∧
    ∀ (j : Fin (m + 1)), ∀ t ∈ Set.Icc (P.angle j.succ) (P.angle j.castSucc),
      ∀ z : Metric.closedBall (0 : ℂ) 1, (z : ℂ) = Complex.exp (t * Complex.I) → u z ∈ T j

/-- The set `π₂(x_1, …, x_m, y)` of *homotopy classes of Whitney polygons* with `m + 1` sides, in
the polygon with the vertices `P`, which connect the points `x_1, …, x_m` and `y`, for the subsets
`T_0, …, T_m`: two of them have one class when one can be deformed into the other by a homotopy all
of whose stages are Whitney polygons that connect these points.

See more: ozsvath-szabo-branched-double-covers p.21
Convention: plain homotopy classes, as for Whitney disks and triangles in this library; moving the vertices on the circle gives the same classes up to a bijection. -/
def PolygonClass (P : PolygonVertices m) (T : Fin (m + 1) → Set X) (x : Fin m → X) (y : X) :
    Type _ :=
  Quot fun u v : {u : C(Metric.closedBall (0 : ℂ) 1, X) // IsWhitneyPolygon P T x y u} =>
    ContinuousMap.HomotopicWith u.1 v.1 (IsWhitneyPolygon P T x y)

end Published2
