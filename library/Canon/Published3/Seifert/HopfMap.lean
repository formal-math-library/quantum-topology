/-
The Hopf map from the three-sphere to the two-sphere.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Hopf map

## Main definition

* `Published3.hopfMap`: the Hopf map in coordinates, from `ℂ²` to `ℝ³`; on the unit sphere it is
  the projection `S³ → S²` of the Hopf bundle.
-/

namespace Published3

open ComplexConjugate

/-- The **Hopf map** `S³ → S²`, the projection of the Hopf bundle, in coordinates: it sends
`(u, v)` to `(2 Re (u v̄), 2 Im (u v̄), |u|² - |v|²)`.  For `|u|² + |v|² = 1` this is the point of
the unit sphere of `ℝ³` with the stereographic coordinate `u / v`, taken from the north pole
`(0, 0, 1)`, which is the image of the points with `v = 0`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.95.
See more: Martelli, An Introduction to Geometric Topology, arXiv:1610.02592, §10.2.4; García Barroso,
González Pérez and Popescu-Pampu, The combinatorics of plane curve singularities, arXiv:1909.06974;
Etingof, Lie groups and Lie algebras, arXiv:2201.09397
Convention: the formula is kept on all of `ℂ²`, where it takes the sphere of radius `r` to the sphere of radius `r ^ 2`; `S² = ℂ ∪ {∞}` through the stereographic projection from the north pole. -/
noncomputable def hopfMap (z : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * (z 0 * conj (z 1)).re, 2 * (z 0 * conj (z 1)).im, ‖z 0‖ ^ 2 - ‖z 1‖ ^ 2]

end Published3
