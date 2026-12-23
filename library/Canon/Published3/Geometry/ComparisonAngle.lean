/-
The comparison angle of three points of a metric space.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.MetricSpace.Basic

/-!
# The comparison angle

Three points of a metric space have the same distances as the vertices of a triangle of the
Euclidean plane. The angles of this triangle are the comparison angles of the three points.

## Main definition

* `Published3.comparisonAngle p y q`: the comparison angle at `y`.
-/

namespace Published3

/-- The **comparison angle** at `y` of the points `p` and `q` of a metric space: the angle of a
Euclidean triangle with the sides `dist p y`, `dist q y` and `dist p q`, opposite to the third side,
by the law of cosines `cos α = (|py|² + |qy|² - |pq|²) / (2 |py| |qy|)`.

Original citation: Burago, Burago, Ivanov, A Course in Metric Geometry.
See more: standard notion (Alexander, Kapovitch, Petrunin, Invitation to Alexandrov geometry: CAT[0] spaces,
arXiv:1701.03483, Section 1.5; Fujioka, Regular points of extremal subsets in Alexandrov spaces,
arXiv:1905.05480, 2.1)
Convention: the vertex is the middle argument, as in Mathlib's angles; the angle is `π / 2` when `y` is one of the other two points, which the source excludes. -/
noncomputable def comparisonAngle {X : Type*} [MetricSpace X] (p y q : X) : ℝ :=
  Real.arccos ((dist p y ^ 2 + dist q y ^ 2 - dist p q ^ 2) / (2 * dist p y * dist q y))

end Published3
