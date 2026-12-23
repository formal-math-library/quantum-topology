/-
Tests for the boundary of a topological manifold.
-/
import Canon.TopManifold.Boundary
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.BoundaryGluing
import Canon.Lemmas.TopManifold.BoundaryLastCoordinate

/-!
# Tests: the boundary of a topological manifold

Values: the bounding hyperplane of the closed half-space, the end points of the unit interval, the
unit sphere of the closed unit ball, the boundary torus of the solid torus, the two ends of a
thickened torus; Euclidean space and the 3-torus have empty boundary.  Properties: a point with a
neighbourhood homeomorphic to an open subset of `ℝⁿ` is not a boundary point, the boundary can be
read in any chart, it agrees with Mathlib's boundary of a manifold with boundary, and
homeomorphisms and open embeddings respect it; half-spaces cut out by the last coordinate, as in
the source, give the same boundary; a space glued from two manifolds with boundary along their
whole boundaries, such as the double of a manifold, has empty boundary.
-/

namespace TopManifold

namespace BoundarySanity

open scoped Manifold

variable {n : ℕ} [NeZero n] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The boundary of the closed half-space is the bounding hyperplane. -/
theorem boundary_halfSpace_eq : boundary n (EuclideanHalfSpace n) = {x | x.1 0 = 0} :=
  boundary_halfSpace

/-- Euclidean space has empty boundary. -/
theorem boundary_euclideanSpace_eq : boundary n (EuclideanSpace ℝ (Fin n)) = ∅ :=
  boundary_euclideanSpace

/-- The boundary of the unit interval consists of its two end points. -/
theorem boundary_unitInterval_eq : boundary 1 unitInterval = {0, 1} :=
  boundary_unitInterval

/-- The boundary of the closed unit ball of `ℝⁿ` is the unit sphere. -/
theorem boundary_closedBall_eq :
    boundary n (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) =
      {x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 |
        ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1} :=
  boundary_closedBall

/-- The boundary of the solid torus `D² × S¹` is the torus `‖z‖ = 1`. -/
theorem boundary_solidTorus_eq :
    boundary 3 (Metric.closedBall (0 : ℂ) 1 × Circle) = {p | ‖(p.1 : ℂ)‖ = 1} :=
  boundary_solidTorus

/-- The boundary of the thickened torus `T² × [0,1]` consists of its two ends. -/
theorem boundary_thickenedTorus_eq :
    boundary 3 ((Circle × Circle) × unitInterval) = {p | p.2 = 0 ∨ p.2 = 1} :=
  boundary_torus_prod_unitInterval

/-- The 3-torus, a closed manifold, has empty boundary. -/
theorem boundary_threeTorus_eq : boundary 3 ((Circle × Circle) × Circle) = ∅ :=
  boundary_torus_prod_circle

/-- A point cannot admit charts of both types: a point in the domain of a chart with values in
`ℝⁿ` is not a boundary point. -/
theorem notMem_boundary_of_chart (Ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n))) {x : X}
    (hx : x ∈ Ψ.source) : x ∉ boundary n X :=
  notMem_boundary_of_mem_source Ψ hx

/-- The boundary does not depend on the chart: in the domain of any chart with values in the
closed half-space, the boundary points are the points sent to the bounding hyperplane. -/
theorem mem_boundary_iff_of_chart (Φ : OpenPartialHomeomorph X (EuclideanHalfSpace n)) {x : X}
    (hx : x ∈ Φ.source) : x ∈ boundary n X ↔ (Φ x).1 0 = 0 :=
  mem_boundary_iff_of_mem_source Φ hx

/-- For a manifold with boundary in Mathlib's sense, charted over the closed half-space, the
boundary is Mathlib's `ModelWithCorners.boundary`. -/
theorem boundary_eq_mathlib_boundary [ChartedSpace (EuclideanHalfSpace n) X] :
    boundary n X = (𝓡∂ n).boundary X :=
  boundary_eq_modelBoundary

/-- A homeomorphism maps the boundary onto the boundary. -/
theorem image_boundary_homeomorph (e : X ≃ₜ Y) : e '' boundary n X = boundary n Y :=
  image_boundary e

/-- The boundary of an open subset is the part of the boundary that lies in it. -/
theorem boundary_open_subset {U : Set X} (hU : IsOpen U) :
    boundary n U = Subtype.val ⁻¹' boundary n X :=
  boundary_subtype_of_isOpen hU

/-- The source cuts the closed half-space out by the last coordinate, Mathlib by the coordinate
of index `0`; the boundary is the same.  A point is a boundary point exactly when a homeomorphism
from an open neighbourhood of it onto an open subset of the half-space `0 ≤ y_last` of `ℝᵐ⁺¹`
sends it to the hyperplane `y_last = 0`. -/
theorem mem_boundary_iff_exists_chart_last_coordinate {m : ℕ} {x : X} :
    x ∈ boundary (m + 1) X ↔
      ∃ Φ : OpenPartialHomeomorph X {y : EuclideanSpace ℝ (Fin (m + 1)) // 0 ≤ y (Fin.last m)},
        x ∈ Φ.source ∧ (Φ x).1 (Fin.last m) = 0 :=
  mem_boundary_iff_exists_chart_last

/-- Gluing along the whole boundary leaves no boundary, as for the double of a manifold: if two
closed sets `A` and `B` cover a space, each of them is a manifold with boundary, and the boundary
of each consists of its points that lie in the other, then the space has empty boundary. -/
theorem boundary_eq_empty_of_isClosed_union {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : A ∪ B = Set.univ)
    (cA : ∀ a : A, ∃ Φ : OpenPartialHomeomorph A (EuclideanHalfSpace n), a ∈ Φ.source)
    (cB : ∀ b : B, ∃ Φ : OpenPartialHomeomorph B (EuclideanHalfSpace n), b ∈ Φ.source)
    (bA : boundary n A = {a : A | (a : X) ∈ B}) (bB : boundary n B = {b : B | (b : X) ∈ A}) :
    boundary n X = ∅ :=
  boundary_eq_empty_of_forall_exists_chart (exists_chart_of_isClosed_union hA hB hAB cA cB bA bB)

end BoundarySanity

end TopManifold
