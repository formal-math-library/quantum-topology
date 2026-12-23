/-
Tests for closed topological manifolds.
-/
import Canon.TopManifold.Closed
import Canon.TopManifold.Basic
import Canon.TopManifold.Boundary
import Canon.Lemmas.TopManifold.Closed

/-!
# Tests: closed manifolds

Examples: the spheres of all dimensions, the circle, the torus and the 3-torus; the empty space
in every dimension and the finite discrete spaces in dimension `0`.

Spaces that are not closed manifolds: Euclidean space and the real line, which are not compact;
the unit interval, the closed unit ball and the product of a nonempty closed manifold with the
unit interval, compact manifolds with boundary points; the closed half-space, whose boundary is
the bounding hyperplane; the circle
with a doubled point, compact and locally Euclidean but not Hausdorff; the circle in dimension
`2`, and the disjoint union of a point and a circle in every dimension.

Properties: the closed manifolds are the compact, Hausdorff, second countable spaces in which
every point has a neighbourhood homeomorphic to an open subset of `ℝⁿ`; second countability is
automatic; the closed manifolds are the compact Hausdorff spaces that can be charted over `ℝⁿ`; for `n ≥ 1` they are the compact manifolds of
`TopManifold.IsTopologicalManifold` with empty `TopManifold.boundary`, and among the compact
manifolds with boundary of Mathlib they are the boundaryless ones; every point has an open
neighbourhood homeomorphic to the whole of `ℝⁿ`; the dimension of a nonempty closed manifold is
well defined; homeomorphic copies, products and disjoint unions of closed manifolds are closed
manifolds; the closed manifolds of dimension `0` are the finite discrete spaces.

Boundaries: the boundary of the half-space is the hyperplane, the boundary of the disc `Dⁿ⁺¹` is
the closed manifold `Sⁿ`, and the boundary of `W × [0, 1]` is `∂W × [0, 1] ∪ W × {0, 1}`.
-/

namespace TopManifold

namespace ClosedSanity

open scoped Manifold

variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Examples -/

/-- The unit sphere of `ℝⁿ⁺¹` is a closed manifold of dimension `n`, for every `n ≥ 0`. -/
theorem closed_sphere (n : ℕ) :
    IsClosedManifold n (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  isClosedManifold_sphere n

/-- The circle is a closed manifold of dimension `1`. -/
theorem closed_circle : IsClosedManifold 1 Circle :=
  isClosedManifold_circle

/-- The torus `S¹ × S¹` is a closed surface. -/
theorem closed_torus : IsClosedManifold 2 (Circle × Circle) :=
  isClosedManifold_torus

/-- The 3-torus is a closed manifold of dimension `3`. -/
theorem closed_threeTorus : IsClosedManifold 3 ((Circle × Circle) × Circle) :=
  isClosedManifold_threeTorus

/-- The empty space is a closed manifold of every dimension. -/
theorem closed_empty : IsClosedManifold n Empty :=
  isClosedManifold_of_isEmpty

/-- A space with two points and the discrete topology, the sphere of dimension `0`, is a closed
manifold of dimension `0`. -/
theorem closed_zero_bool : IsClosedManifold 0 Bool :=
  isClosedManifold_zero_of_finite

/-! ### Spaces that are not closed manifolds -/

/-- Euclidean space `ℝⁿ`, `n ≥ 1`, has a chart at every point but is not a closed manifold of
any dimension: it is not compact. -/
theorem not_closed_euclideanSpace {m : ℕ} [NeZero n] :
    (∀ x : EuclideanSpace ℝ (Fin n),
      ∃ Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
        x ∈ Φ.source) ∧
      ¬ IsClosedManifold m (EuclideanSpace ℝ (Fin n)) :=
  ⟨fun x => ⟨OpenPartialHomeomorph.refl _, Set.mem_univ x⟩, not_isClosedManifold_euclideanSpace⟩

/-- The real line is not a closed manifold of dimension `1`. -/
theorem not_closed_real : ¬ IsClosedManifold 1 ℝ :=
  not_isClosedManifold_real

/-- The unit interval is a compact manifold of dimension `1` with two boundary points, so it is
not a closed manifold. -/
theorem not_closed_unitInterval :
    IsTopologicalManifold 1 unitInterval ∧ ¬ IsClosedManifold 1 unitInterval :=
  ⟨isTopologicalManifold_unitInterval, not_isClosedManifold_unitInterval⟩

/-- The closed unit ball of `ℝⁿ`, `n ≥ 1`, is a compact manifold of dimension `n` whose boundary
is the unit sphere, so it is not a closed manifold; its boundary sphere is one, by
`closed_sphere`. -/
theorem not_closed_closedBall [NeZero n] :
    IsTopologicalManifold n (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
      ¬ IsClosedManifold n (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  ⟨isTopologicalManifold_closedBall, not_isClosedManifold_closedBall⟩

/-- For a nonempty closed manifold `W` of dimension `n`, the product `W × [0, 1]` is not a closed
manifold of dimension `n + 1`: the points of `W × {0}` and `W × {1}` are boundary points. -/
theorem not_closed_prod_unitInterval [Nonempty X] (hX : IsClosedManifold n X) :
    ¬ IsClosedManifold (n + 1) (X × unitInterval) :=
  hX.not_isClosedManifold_prod_unitInterval

/-- The boundary of the closed half-space of `ℝⁿ`, `n ≥ 1`, is the bounding hyperplane, a copy of
`ℝⁿ⁻¹`; so the half-space is not a closed manifold. -/
theorem boundary_halfSpace_not_closed [NeZero n] :
    boundary n (EuclideanHalfSpace n) = {x | x.1 0 = 0} ∧
      ¬ IsClosedManifold n (EuclideanHalfSpace n) :=
  ⟨boundary_halfSpace, not_isClosedManifold_halfSpace⟩

/-- The boundary of the disc `Dⁿ⁺¹`, the closed unit ball of `ℝⁿ⁺¹`, is the sphere `Sⁿ`: the
sphere is a closed manifold of dimension `n`, and the disc is not a closed manifold. -/
theorem boundary_disc_sphere (n : ℕ) :
    boundary (n + 1) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) =
        {x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 |
          ‖(x : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1} ∧
      IsClosedManifold n (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∧
      ¬ IsClosedManifold (n + 1) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  ⟨boundary_closedBall, isClosedManifold_sphere n, not_isClosedManifold_closedBall⟩

/-- The boundary of `W × [0, 1]`, for a manifold with boundary `W` of dimension `k ≥ 1`, consists
of `∂W × [0, 1]` and of the two ends `W × {0}` and `W × {1}`; for a closed manifold `W` it
consists of the two ends. -/
theorem boundary_prod_unitInterval {k : ℕ} [NeZero k] (hW : IsTopologicalManifold k X) :
    boundary (k + 1) (X × unitInterval) = {p | p.1 ∈ boundary k X ∨ p.2 = 0 ∨ p.2 = 1} ∧
      (IsClosedManifold k X →
        boundary (k + 1) (X × unitInterval) = {p | p.2 = 0 ∨ p.2 = 1}) :=
  ⟨hW.boundary_prod_unitInterval, fun h => h.boundary_prod_unitInterval⟩

/-- The cylinder `S¹ × [0, 1]` is not a closed surface. -/
theorem not_closed_cylinder : ¬ IsClosedManifold 2 (Circle × unitInterval) :=
  isClosedManifold_circle.not_isClosedManifold_prod_unitInterval

/-- The circle with a doubled point is compact and second countable and every point of it has a
neighbourhood homeomorphic to an open subset of `ℝ¹`, but it is not a closed manifold, because
it is not Hausdorff. -/
theorem not_closed_doubledCircle :
    (CompactSpace (DoubledPoint Circle 1) ∧ SecondCountableTopology (DoubledPoint Circle 1) ∧
      ∀ p : DoubledPoint Circle 1,
        ∃ Φ : OpenPartialHomeomorph (DoubledPoint Circle 1) (EuclideanSpace ℝ (Fin 1)),
          p ∈ Φ.source) ∧
      ¬ IsClosedManifold 1 (DoubledPoint Circle 1) :=
  ⟨doubledCircle_compact_secondCountable_charts, not_isClosedManifold_doubledCircle⟩

/-- The circle is not a closed manifold of dimension `2`. -/
theorem not_closed_two_circle : ¬ IsClosedManifold 2 Circle :=
  not_isClosedManifold_two_circle

/-- The disjoint union of a point and a circle is compact and Hausdorff, and each of its points
has a neighbourhood homeomorphic to an open subset of `ℝ⁰` or of `ℝ¹`, but it is not a closed
manifold of any dimension: the dimension is the same at all points. -/
theorem not_closed_point_sum_circle : ∀ n : ℕ, ¬ IsClosedManifold n (Unit ⊕ Circle) :=
  fun _ => not_isClosedManifold_unit_sum_circle

/-- A point is a closed manifold of dimension `0` only. -/
theorem closed_unit_iff : IsClosedManifold n Unit ↔ n = 0 :=
  ⟨fun h => (h.dim_unique isClosedManifold_zero_of_finite), fun h => h ▸
    isClosedManifold_zero_of_finite⟩

/-! ### Properties -/

/-- A closed manifold is compact, Hausdorff and second countable. -/
theorem compact_t2_secondCountable (h : IsClosedManifold n X) :
    CompactSpace X ∧ T2Space X ∧ SecondCountableTopology X :=
  ⟨h.compactSpace, h.t2Space, h.secondCountableTopology⟩

/-- The interior points of a manifold with boundary are the points with a neighbourhood
homeomorphic to an open subset of `ℝⁿ`: the closed manifolds of dimension `n` are the compact,
Hausdorff, second countable spaces in which every point has such a neighbourhood. -/
theorem iff_forall_exists_chart :
    IsClosedManifold n X ↔ CompactSpace X ∧ T2Space X ∧ SecondCountableTopology X ∧
      ∀ x : X, ∃ Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ Φ.source :=
  isClosedManifold_iff_forall_exists_chart

/-- Second countability is automatic: a compact Hausdorff space in which every point has a
neighbourhood homeomorphic to an open subset of `ℝⁿ` is a closed manifold. -/
theorem iff_of_compactSpace :
    IsClosedManifold n X ↔ CompactSpace X ∧ T2Space X ∧
      ∀ x : X, ∃ Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ Φ.source :=
  isClosedManifold_iff_of_compactSpace

/-- Link with Mathlib: the closed manifolds of dimension `n` are the compact Hausdorff spaces
that admit a structure of charted space over `ℝⁿ`. -/
theorem iff_nonempty_chartedSpace :
    IsClosedManifold n X ↔
      CompactSpace X ∧ T2Space X ∧ Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) X) :=
  isClosedManifold_iff_nonempty_chartedSpace

/-- A compact Hausdorff space charted over `ℝⁿ` is a closed manifold. -/
theorem of_chartedSpace [CompactSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] : IsClosedManifold n X :=
  .of_chartedSpace

/-- A closed manifold is a compact manifold without boundary: in dimension `n ≥ 1` the closed
manifolds are the compact manifolds of `TopManifold.IsTopologicalManifold` whose set
`TopManifold.boundary` of boundary points is empty. -/
theorem iff_isTopologicalManifold_and_boundary_eq_empty [NeZero n] :
    IsClosedManifold n X ↔ IsTopologicalManifold n X ∧ CompactSpace X ∧ boundary n X = ∅ :=
  isClosedManifold_iff_isTopologicalManifold

/-- Among the compact Hausdorff manifolds with boundary of Mathlib, charted over the closed
half-space, the closed manifolds are the boundaryless ones. -/
theorem iff_boundarylessManifold [NeZero n] [CompactSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace n) X] :
    IsClosedManifold n X ↔ BoundarylessManifold (𝓡∂ n) X :=
  isClosedManifold_iff_boundarylessManifold

/-- Every point of a closed manifold is an interior point: it has an open neighbourhood
homeomorphic to the whole of `ℝⁿ`. -/
theorem exists_isOpen_homeomorph (h : IsClosedManifold n X) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin n)) :=
  h.exists_isOpen_homeomorph x

/-- The dimension can be read in any chart: if a point of a closed manifold of dimension `n` has
a neighbourhood homeomorphic to an open subset of `ℝᵐ`, then `m = n`. -/
theorem eq_of_chart {m : ℕ} (h : IsClosedManifold n X)
    (Ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin m))) {x : X} (hx : x ∈ Ψ.source) :
    m = n :=
  h.eq_of_mem_source Ψ hx

/-- A nonempty space is a closed manifold of at most one dimension. -/
theorem dim_unique {m : ℕ} [Nonempty X] (hm : IsClosedManifold m X)
    (hn : IsClosedManifold n X) : m = n :=
  hm.dim_unique hn

/-- Being a closed manifold of dimension `n` is invariant under homeomorphisms. -/
theorem iff_of_homeomorph (e : X ≃ₜ Y) : IsClosedManifold n X ↔ IsClosedManifold n Y :=
  ⟨fun h => h.of_homeomorph e, fun h => h.of_homeomorph e.symm⟩

/-- The product of closed manifolds of dimensions `m` and `n` is a closed manifold of dimension
`m + n`. -/
theorem prod {m : ℕ} (hX : IsClosedManifold m X) (hY : IsClosedManifold n Y) :
    IsClosedManifold (m + n) (X × Y) :=
  hX.prod hY

/-- The disjoint union of two closed manifolds of dimension `n` is a closed manifold of
dimension `n`; in particular a closed manifold need not be connected. -/
theorem sum (hX : IsClosedManifold n X) (hY : IsClosedManifold n Y) :
    IsClosedManifold n (X ⊕ Y) :=
  hX.sum hY

/-- Two disjoint circles form a closed manifold of dimension `1` that is not connected. -/
theorem closed_two_circles :
    IsClosedManifold 1 (Circle ⊕ Circle) ∧ ¬ ConnectedSpace (Circle ⊕ Circle) :=
  ⟨isClosedManifold_circle.sum isClosedManifold_circle, fun h => by
    have h1 : IsClopen (Set.range (Sum.inl : Circle → Circle ⊕ Circle)) :=
      ⟨isClosed_range_inl, isOpen_range_inl⟩
    have h2 := h1.eq_univ ⟨Sum.inl 1, Set.mem_range_self _⟩
    have h3 : (Sum.inr 1 : Circle ⊕ Circle) ∈ Set.range (Sum.inl : Circle → Circle ⊕ Circle) :=
      h2 ▸ Set.mem_univ _
    obtain ⟨_, h4⟩ := h3
    exact Sum.inl_ne_inr h4⟩

/-- The closed manifolds of dimension `0` are the finite discrete spaces. -/
theorem zero_iff : IsClosedManifold 0 X ↔ Finite X ∧ DiscreteTopology X :=
  isClosedManifold_zero_iff

end ClosedSanity

end TopManifold
