/-
Tests for topological manifolds.
-/
import Canon.TopManifold.Basic
import Canon.TopManifold.Boundary
import Canon.Lemmas.Checks.LastCoordinateCharts
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.NonManifolds

/-!
# Tests: topological manifolds

Examples: Euclidean space, the closed half-space, the real line, the unit interval, the circle,
the closed unit ball; among surfaces the closed disc, the sphere, the torus, the annulus, the
square and the Möbius band; in dimension 3 the solid torus, the thickened torus and the 3-torus;
in dimension 0 the point, the integers and the two end points of the unit interval.

Spaces that are not manifolds: `ℝⁿ` is not a manifold of another dimension, the circle is not a
surface, a disjoint union of Euclidean spaces of two dimensions is a manifold of no dimension, a
nonempty discrete space is a manifold of no positive dimension, and neither the real line nor the
rationals are manifolds of dimension 0.  The line with two origins and the disjoint union of
uncountably many lines have a chart at every point, but the first is not Hausdorff and the second
is not second countable.

Properties: in positive dimension every point has a chart of one of the two types, the half-space
may be cut out by the last coordinate, as in the source, and the manifolds are the second
countable Hausdorff spaces that can be charted over Mathlib's half-space, where the charts may
send the points anywhere; the manifolds of dimension 0 are the countable discrete spaces; for
compact spaces second countability is automatic, so the compact surfaces of
`Manifold3.IsProperSurface` are surfaces; the dimension is determined by any chart; in a manifold
the boundary points of `TopManifold.boundary` are the points without a chart of type (i), and the
boundary is a manifold of one dimension less, without boundary; open subspaces, homeomorphic
copies, products with manifolds without boundary or with manifolds of dimension 1, and total
spaces of `I`-bundles over manifolds are manifolds.
-/

namespace TopManifold

namespace BasicSanity

variable {n : ℕ} [NeZero n] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Examples -/

omit [NeZero n] in
/-- Euclidean space `ℝⁿ` is an `n`-dimensional manifold, for every `n`: the one-point space `ℝ⁰`
is a manifold of dimension 0. -/
theorem manifold_euclideanSpace : IsTopologicalManifold n (EuclideanSpace ℝ (Fin n)) :=
  isTopologicalManifold_euclideanSpace

/-- The closed half-space of `ℝⁿ` is an `n`-dimensional manifold. -/
theorem manifold_halfSpace : IsTopologicalManifold n (EuclideanHalfSpace n) :=
  isTopologicalManifold_halfSpace

/-- The real line is a manifold of dimension 1. -/
theorem manifold_real : IsTopologicalManifold 1 ℝ :=
  isTopologicalManifold_real

/-- The unit interval is a manifold of dimension 1. -/
theorem manifold_unitInterval : IsTopologicalManifold 1 unitInterval :=
  isTopologicalManifold_unitInterval

/-- The circle is a manifold of dimension 1. -/
theorem manifold_circle : IsTopologicalManifold 1 Circle :=
  isTopologicalManifold_circle

/-- The closed unit ball of `ℝⁿ` is an `n`-dimensional manifold. -/
theorem manifold_closedBall :
    IsTopologicalManifold n (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  isTopologicalManifold_closedBall

/-- The closed unit disc of `ℂ` is a surface, and its boundary points are the points of the unit
circle. -/
theorem surface_disc :
    IsTopologicalManifold 2 (Metric.closedBall (0 : ℂ) 1) ∧
      boundary 2 (Metric.closedBall (0 : ℂ) 1) =
        {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} :=
  ⟨isTopologicalManifold_complexClosedBall, boundary_complexClosedBall⟩

/-- The 2-sphere is a surface. -/
theorem surface_sphere :
    IsTopologicalManifold 2 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  isTopologicalManifold_sphere

/-- The torus `S¹ × S¹` is a surface without boundary. -/
theorem surface_torus :
    IsTopologicalManifold 2 (Circle × Circle) ∧ boundary 2 (Circle × Circle) = ∅ :=
  ⟨isTopologicalManifold_torus,
    (isTopologicalManifold_torus.boundary_eq_empty_iff).2 exists_chart_circle_prod_circle⟩

/-- The annulus `[0, 1] × S¹` is a surface. -/
theorem surface_annulus : IsTopologicalManifold 2 (unitInterval × Circle) :=
  isTopologicalManifold_annulus

/-- The square `[0, 1] × [0, 1]` is a surface: its corners are not singular. -/
theorem surface_square : IsTopologicalManifold 2 (unitInterval × unitInterval) :=
  isTopologicalManifold_square

/-- The closed Möbius band, the total space of the twisted `I`-bundle over the circle, is a
surface. -/
theorem surface_moebiusBand : IsTopologicalManifold 2 CompactMoebiusBand :=
  isTopologicalManifold_compactMoebiusBand

/-- The solid torus `D² × S¹` is a manifold of dimension 3. -/
theorem manifold_solidTorus : IsTopologicalManifold 3 (Metric.closedBall (0 : ℂ) 1 × Circle) :=
  isTopologicalManifold_solidTorus

/-- The thickened torus `[0, 1] × T²` is a manifold of dimension 3. -/
theorem manifold_thickenedTorus : IsTopologicalManifold 3 (unitInterval × (Circle × Circle)) :=
  isTopologicalManifold_thickenedTorus

/-- The 3-torus `T² × S¹`, a torus bundle over the circle, is a manifold of dimension 3 without
boundary. -/
theorem manifold_threeTorus :
    IsTopologicalManifold 3 ((Circle × Circle) × Circle) ∧
      boundary 3 ((Circle × Circle) × Circle) = ∅ :=
  ⟨isTopologicalManifold_threeTorus, boundary_torus_prod_circle⟩

omit [NeZero n] in
/-- As in the source, the empty space is a manifold of every dimension; this is why `dim_unique`
below asks for a nonempty space. -/
theorem manifold_empty : IsTopologicalManifold n Empty :=
  ⟨inferInstance, inferInstance, fun x => x.elim⟩

/-- A point is a manifold of dimension 0. -/
theorem manifold_zero_point : IsTopologicalManifold 0 Unit :=
  isTopologicalManifold_zero_iff.2 ⟨inferInstance, inferInstance⟩

/-- The integers are a manifold of dimension 0. -/
theorem manifold_zero_int : IsTopologicalManifold 0 ℤ :=
  isTopologicalManifold_zero_iff.2 ⟨inferInstance, inferInstance⟩

/-- The boundary of the unit interval, its two end points, is a manifold of dimension 0. -/
theorem manifold_zero_boundary_unitInterval :
    IsTopologicalManifold 0 (boundary 1 unitInterval) ∧ boundary 1 unitInterval = {0, 1} :=
  ⟨isTopologicalManifold_unitInterval.isTopologicalManifold_boundary, boundary_unitInterval⟩

/-! ### Spaces that are not manifolds -/

omit [NeZero n] in
/-- Invariance of dimension: `ℝⁿ` is an `m`-dimensional manifold only for `m = n`, for all `m`
and `n`, zero included. -/
theorem manifold_euclideanSpace_iff {m : ℕ} :
    IsTopologicalManifold m (EuclideanSpace ℝ (Fin n)) ↔ m = n :=
  isTopologicalManifold_euclideanSpace_iff

/-- The plane is not a manifold of dimension 3. -/
theorem not_three_plane : ¬ IsTopologicalManifold 3 (EuclideanSpace ℝ (Fin 2)) := fun h => by
  have := isTopologicalManifold_euclideanSpace_iff.mp h
  omega

/-- The circle is not a surface. -/
theorem not_two_circle : ¬ IsTopologicalManifold 2 Circle :=
  not_isTopologicalManifold_two_circle

omit [NeZero n] in
/-- The disjoint union of a line and a plane is a manifold of no dimension: the dimension of the
charts is the same at all points. -/
theorem not_line_sum_plane :
    ¬ IsTopologicalManifold n (EuclideanSpace ℝ (Fin 1) ⊕ EuclideanSpace ℝ (Fin 2)) :=
  not_isTopologicalManifold_sum (by decide)

/-- A point is not a manifold of positive dimension. -/
theorem not_point : ¬ IsTopologicalManifold n Unit :=
  not_isTopologicalManifold_of_discreteTopology

/-- The integers are not a manifold of positive dimension. -/
theorem not_int : ¬ IsTopologicalManifold n ℤ :=
  not_isTopologicalManifold_of_discreteTopology

/-- The real line is not a manifold of dimension 0: it is not discrete. -/
theorem not_zero_real : ¬ IsTopologicalManifold 0 ℝ := fun h => by
  have := isTopologicalManifold_euclideanSpace_iff.1
    (h.of_homeomorph ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
      (Homeomorph.funUnique (Fin 1) ℝ)).symm)
  omega

/-- The rational numbers are countable, second countable and Hausdorff, but they are not a
manifold of dimension 0, because no point of them is open. -/
theorem not_zero_rat : ¬ IsTopologicalManifold 0 ℚ := fun h =>
  have := h.discreteTopology
  not_isOpen_singleton (0 : ℚ) (isOpen_discrete _)

/-- The line with two origins is second countable and every point of it has a neighbourhood
homeomorphic to an open subset of `ℝ¹`, but it is not a manifold, because it is not Hausdorff. -/
theorem not_lineWithTwoOrigins :
    (SecondCountableTopology (DoubledPoint ℝ 0) ∧ ∀ p : DoubledPoint ℝ 0,
      ∃ Φ : OpenPartialHomeomorph (DoubledPoint ℝ 0) (EuclideanSpace ℝ (Fin 1)), p ∈ Φ.source) ∧
      ¬ IsTopologicalManifold 1 (DoubledPoint ℝ 0) :=
  ⟨⟨DoubledPoint.secondCountableTopology, exists_chart_lineWithTwoOrigins⟩, fun h =>
    not_t2Space_lineWithTwoOrigins h.t2Space⟩

/-- The disjoint union of uncountably many lines, one for each real number, is Hausdorff and
every point of it has a neighbourhood homeomorphic to an open subset of `ℝ¹`, but it is not a
manifold, because it is not second countable. -/
theorem not_uncountable_sum_lines :
    (T2Space (Σ _ : ℝ, ℝ) ∧ ∀ p : Σ _ : ℝ, ℝ,
      ∃ Φ : OpenPartialHomeomorph (Σ _ : ℝ, ℝ) (EuclideanSpace ℝ (Fin 1)), p ∈ Φ.source) ∧
      ¬ IsTopologicalManifold 1 (Σ _ : ℝ, ℝ) :=
  ⟨⟨inferInstance, Sigma.exists_chart Real.exists_chart_euclideanSpace⟩, fun h =>
    not_secondCountableTopology_sigma h.secondCountableTopology⟩

/-! ### Properties -/

/-- In positive dimension the definition is the source's, with its two types of charts: the space
is second countable and Hausdorff, and every point has a chart onto an open subset of `ℝⁿ`, or a
chart onto an open subset of the closed half-space that sends it to the bounding hyperplane. -/
theorem iff_forall_exists_chart :
    IsTopologicalManifold n X ↔ SecondCountableTopology X ∧ T2Space X ∧
      ∀ x : X, (∃ Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ Φ.source) ∨
        x ∈ boundary n X :=
  isTopologicalManifold_iff

/-- In dimension 0 a chart is a homeomorphism from an open neighbourhood onto an open subset of
the one-point space `ℝ⁰`, so the manifolds of dimension 0 are the countable discrete spaces. -/
theorem zero_iff : IsTopologicalManifold 0 X ↔ Countable X ∧ DiscreteTopology X :=
  isTopologicalManifold_zero_iff

/-- A manifold of dimension 0 has only charts of type (i). -/
theorem zero_exists_chart (h : IsTopologicalManifold 0 X) (x : X) :
    ∃ Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 0)), x ∈ Φ.source :=
  h.exists_chart_zero x

/-- Link with Mathlib: the `n`-dimensional manifolds are the second countable Hausdorff spaces
that admit a structure of charted space over the closed half-space `EuclideanHalfSpace n`. -/
theorem iff_nonempty_chartedSpace :
    IsTopologicalManifold n X ↔
      SecondCountableTopology X ∧ T2Space X ∧ Nonempty (ChartedSpace (EuclideanHalfSpace n) X) :=
  isTopologicalManifold_iff_nonempty_chartedSpace

/-- A second countable Hausdorff space charted over the closed half-space is a manifold. -/
theorem of_chartedSpace_halfSpace [SecondCountableTopology X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace n) X] : IsTopologicalManifold n X :=
  .of_chartedSpace

/-- A second countable Hausdorff space charted over `ℝⁿ` is a manifold without boundary. -/
theorem of_chartedSpace_euclideanSpace [SecondCountableTopology X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] :
    IsTopologicalManifold n X ∧ boundary n X = ∅ :=
  ⟨.of_chartedSpace_euclideanSpace, boundary_eq_empty_of_chartedSpace⟩

/-- The charts may send the points anywhere: a second countable Hausdorff space in which every
point lies in the domain of a homeomorphism onto an open subset of the closed half-space is a
manifold. -/
theorem of_forall_exists_chart [SecondCountableTopology X] [T2Space X]
    (h : ∀ x : X, ∃ Φ : OpenPartialHomeomorph X (EuclideanHalfSpace n), x ∈ Φ.source) :
    IsTopologicalManifold n X :=
  isTopologicalManifold_of_forall_exists_chart h

/-- For a compact space second countability is automatic: a compact Hausdorff space in which
every point lies in the domain of a homeomorphism onto an open subset of the closed half-space
is a manifold. -/
theorem of_compactSpace [CompactSpace X] [T2Space X]
    (h : ∀ x : X, ∃ Φ : OpenPartialHomeomorph X (EuclideanHalfSpace n), x ∈ Φ.source) :
    IsTopologicalManifold n X :=
  isTopologicalManifold_of_compactSpace h

/-- A compact surface properly embedded in a space, in the sense of `Manifold3.IsProperSurface`,
is a surface. -/
theorem of_isProperSurface {S : Set X} (h : Manifold3.IsProperSurface S) :
    IsTopologicalManifold 2 S :=
  isTopologicalManifold_of_isProperSurface h

omit [NeZero n] in
/-- A manifold is Hausdorff and second countable. -/
theorem t2Space_and_secondCountableTopology (h : IsTopologicalManifold n X) :
    T2Space X ∧ SecondCountableTopology X :=
  ⟨h.t2Space, h.secondCountableTopology⟩

omit [NeZero n] in
/-- The dimension can be read in any chart: if a point of an `n`-dimensional manifold has a
neighbourhood homeomorphic to an open subset of `ℝᵐ`, then `m = n`. -/
theorem eq_of_chart {m : ℕ} (h : IsTopologicalManifold n X)
    (Ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin m))) {x : X} (hx : x ∈ Ψ.source) :
    m = n :=
  h.eq_of_mem_source Ψ hx

omit [NeZero n] in
/-- A nonempty space is a manifold of at most one dimension, zero included. -/
theorem dim_unique {m : ℕ} [Nonempty X] (hm : IsTopologicalManifold m X)
    (hn : IsTopologicalManifold n X) : m = n :=
  hm.dim_unique hn

/-- No point of a manifold has charts of both types: the boundary points, the points with a
chart of type (ii), are exactly the points without a chart of type (i). -/
theorem mem_boundary_iff_not_exists_chart (h : IsTopologicalManifold n X) (x : X) :
    x ∈ boundary n X ↔
      ¬ ∃ Ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ Ψ.source :=
  h.mem_boundary_iff x

/-- A manifold has empty boundary exactly when every point has a neighbourhood homeomorphic to an
open subset of `ℝⁿ`. -/
theorem boundary_eq_empty_iff (h : IsTopologicalManifold n X) :
    boundary n X = ∅ ↔
      ∀ x : X, ∃ Ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ Ψ.source :=
  h.boundary_eq_empty_iff

/-- The boundary of a manifold of dimension `n + 1` is a manifold of dimension `n`, and it has no
boundary points. -/
theorem boundary_manifold (h : IsTopologicalManifold (n + 1) X) :
    IsTopologicalManifold n (boundary (n + 1) X) ∧ boundary n (boundary (n + 1) X) = ∅ :=
  h.boundary

omit [NeZero n] in
/-- The boundary of a manifold of dimension `n + 1` is a manifold of dimension `n` for every `n`:
the boundary of a manifold of dimension 1 is a countable discrete space. -/
theorem boundary_manifold_of_succ (h : IsTopologicalManifold (n + 1) X) :
    IsTopologicalManifold n (boundary (n + 1) X) :=
  h.isTopologicalManifold_boundary

/-- The boundary of the solid torus `D² × S¹` is a surface. -/
theorem surface_boundary_solidTorus :
    IsTopologicalManifold 2 (boundary 3 (Metric.closedBall (0 : ℂ) 1 × Circle)) :=
  isTopologicalManifold_solidTorus.boundary.1

omit [NeZero n] in
/-- Being a manifold of dimension `n` is invariant under homeomorphisms. -/
theorem iff_of_homeomorph (e : X ≃ₜ Y) :
    IsTopologicalManifold n X ↔ IsTopologicalManifold n Y :=
  ⟨fun h => h.of_homeomorph e, fun h => h.of_homeomorph e.symm⟩

omit [NeZero n] in
/-- An open subset of a manifold is a manifold of the same dimension. -/
theorem of_isOpen (h : IsTopologicalManifold n X) {U : Set X} (hU : IsOpen U) :
    IsTopologicalManifold n U :=
  h.of_isOpen hU

/-- The product of a `k`-dimensional manifold with a second countable Hausdorff space in which
every point has a neighbourhood homeomorphic to an open subset of `ℝᵐ` is a manifold of dimension
`k + m`. -/
theorem prod {k m : ℕ} [NeZero k] [NeZero (k + m)] (hY : IsTopologicalManifold k Y)
    [SecondCountableTopology X] [T2Space X]
    (hX : ∀ x : X, ∃ φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin m)), x ∈ φ.source) :
    IsTopologicalManifold (k + m) (Y × X) :=
  hY.prod hX

/-- The product of a manifold of dimension `k` and a manifold of dimension 1, both possibly with
boundary, is a manifold of dimension `k + 1`. -/
theorem prod_one {k : ℕ} [NeZero k] (hY : IsTopologicalManifold k Y)
    (hX : IsTopologicalManifold 1 X) : IsTopologicalManifold (k + 1) (Y × X) :=
  hY.prod_one hX

/-- The total space of an `I`-bundle over a manifold of dimension `k`, possibly with boundary, is
a manifold of dimension `k + 1`; so an `I`-bundle over a surface is a manifold of dimension 3. -/
theorem of_isIBundle {k : ℕ} [NeZero k] {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    {p : E → B} (h : IsIBundle p) (hB : IsTopologicalManifold k B) :
    IsTopologicalManifold (k + 1) E :=
  hB.of_isIBundle h

end BasicSanity

end TopManifold

namespace ComplementaryLemmas.TopManifoldTests

open TopManifold

/-- **The source's definition.**  In positive dimension a manifold is a second countable Hausdorff
space in which every point `x` has a homeomorphism `Φ : U → V` from an open neighbourhood, where
`V` is an open subset of `ℝⁿ`, or an open subset of the half-space `xₙ ≥ 0` of the last coordinate
and the last coordinate of `Φ x` vanishes.  So it makes no difference which coordinate cuts out the
half-space. -/
theorem isTopologicalManifold_iff_lastCoordinate {n : ℕ} {X : Type*} [TopologicalSpace X] :
    IsTopologicalManifold (n + 1) X ↔ SecondCountableTopology X ∧ T2Space X ∧
      ∀ x : X, ∃ (U : Set X) (hx : x ∈ U), IsOpen U ∧
        ((∃ V : Set (EuclideanSpace ℝ (Fin (n + 1))), IsOpen V ∧ Nonempty (U ≃ₜ V)) ∨
          ∃ (V : Set {y : EuclideanSpace ℝ (Fin (n + 1)) // 0 ≤ y (Fin.last n)}) (Φ : U ≃ₜ V),
            IsOpen V ∧ (Φ ⟨x, hx⟩).1.1 (Fin.last n) = 0) := by
  rw [Checks.LastCoordinateCharts.isTopologicalManifold_iff]
  refine and_congr_right' (and_congr_right' (forall_congr' fun x => ⟨?_, ?_⟩))
  · rintro (⟨U, hU, hx, h⟩ | ⟨U, hx, V, Φ, hU, hV, h⟩)
    · exact ⟨U, hx, hU, .inl h⟩
    · exact ⟨U, hx, hU, .inr ⟨V, Φ, hV, h⟩⟩
  · rintro ⟨U, hx, hU, h | ⟨V, Φ, hV, h⟩⟩
    · exact .inl ⟨U, hU, hx, h⟩
    · exact .inr ⟨U, hx, V, Φ, hU, hV, h⟩

end ComplementaryLemmas.TopManifoldTests
