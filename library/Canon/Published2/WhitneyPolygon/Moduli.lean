/-
Moduli spaces of holomorphic polygons of all conformal types.
-/
import Canon.Published2.WhitneyPolygon.Holomorphic
import Mathlib.Topology.Connected.PathConnected

/-!
# Moduli spaces of holomorphic polygons

A polygon with more than three sides has more than one conformal type: an automorphism of the disk
moves three of its vertices to given points of the circle, and the others remain free.  The
holomorphic polygons in a homotopy class have any conformal type.

## Main definitions

* `Published2.IsPolygonRepresentative Q u φ`: the polygon `u` with the vertices `Q` is in the class
  `φ`, which is a class of polygons with other vertices.
* `Published2.polygonModuli I J φ`: the moduli space of holomorphic polygons in the class `φ`.
-/

open Metric

open scoped ContDiff Manifold

namespace Published2

variable {X : Type*} [TopologicalSpace X] {m : ℕ} {P : PolygonVertices m} {T : Fin (m + 1) → Set X}
  {x : Fin m → X} {y : X}

/-- The Whitney polygon `u` with the vertices `Q` is a *representative* of the class `φ` of Whitney
polygons with the vertices `P`: it can be deformed into a member of the class through Whitney
polygons whose vertices move along the circle, from `Q` to `P`.

See more: ozsvath-szabo-branched-double-covers p.21
Convention: the source has one standard polygon, whose complex structure varies; here the disk keeps its complex structure and the vertices move. -/
def IsPolygonRepresentative (Q : PolygonVertices m) (u : C(closedBall (0 : ℂ) 1, X))
    (φ : PolygonClass P T x y) : Prop :=
  ∃ v : {v : C(closedBall (0 : ℂ) 1, X) // IsWhitneyPolygon P T x y v}, Quot.mk _ v = φ ∧
    ∃ (H : Path u v.1) (V : unitInterval → PolygonVertices m), V 0 = Q ∧ V 1 = P ∧
      (∀ j, Continuous fun t => (V t).angle j) ∧ ∀ t, IsWhitneyPolygon (V t) T x y (H t)

/-- The *moduli space* `M_J(φ)` of the holomorphic polygons in the class `φ`.  Its points are the
pairs of a position `Q` of the vertices and a `J`-holomorphic polygon `u` with these vertices that
represents `φ`.  The first three vertices are those of the class, which leaves no automorphism of
the disk, and the others are free.  So holomorphic rectangles have one parameter for the conformal
type, and the vertices of a triangle are fixed.

See more: ozsvath-szabo-branched-double-covers p.21 ; ozsvath-szabo-holomorphic-disks p.73
Convention: the almost complex structures may depend on the conformal type of the polygon and on its points; for polygons with two sides the translations of the strip are not divided out. -/
def polygonModuli {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H X] [IsManifold I ∞ X]
    (J : PolygonVertices m → ℂ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p)
    (φ : PolygonClass P T x y) : Set (PolygonVertices m × C(closedBall (0 : ℂ) 1, X)) :=
  {q | (∀ i : Fin (m + 2), (i : ℕ) < 3 → q.1.angle i = P.angle i) ∧
    IsHolomorphicPolygon I (J q.1) q.1 T x y q.2 ∧ IsPolygonRepresentative q.1 q.2 φ}

end Published2
