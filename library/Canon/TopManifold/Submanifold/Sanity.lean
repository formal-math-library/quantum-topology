/-
Tests for submanifolds of topological manifolds.
-/
import Canon.TopManifold.Submanifold
import Canon.Knot.FigureEight
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Obstructions
import Canon.Lemmas.TopManifold.SmoothLink

/-!
# Tests for submanifolds, proper submanifolds and locally flat knots

* Values: the model planes `coordPlane n k`.
* Examples: the flat disc `x₂ = x₃ = 0` in the closed unit ball of `ℝ⁴` (the cone on the standard
  unknot) and, generally, the flat `k`-disc in the closed unit ball of `ℝⁿ`; the closed ball,
  `ℝⁿ` and the closed half-space as manifolds; great spheres in the unit sphere; the standard
  unknot `(a, b) ↦ (a, b, 0, 0)` of the `3`-sphere, a locally flat knot whose image is the great
  circle; the parametrization of every smooth knot of a smooth `3`-manifold, such as the
  figure-eight knot of `ℝ³`; closed discs and half-planes in `ℝⁿ`, which need charts of type (γ).
* Non-examples: the rationals have no submanifolds, not even the empty one, being no manifold;
  a point is not a submanifold of positive dimension, and a point of the boundary
  is not a proper submanifold of dimension `0`; a closed half-space, a
  punctured plane and a closed disc are submanifolds of `ℝⁿ` that are not proper; a constant map
  and the map `(a, b) ↦ (b / a, 0, 0)` onto a straight line are not knots, and no knot has a
  straight line, an arc or a circle in the boundary as its image; the inclusion of the unit circle
  in the plane is an embedding that is not a knot.
* Dimension zero: in a space modelled on `ℝ⁰`, that is a discrete one, every subset is a
  submanifold of dimension `0`, and a point with a chart of a `0`-manifold is isolated; a point
  of `ℝⁿ` is a submanifold of dimension `0` for every `n`, `n = 0` included.
* Properties: proper submanifolds are closed submanifolds; invariance under homeomorphisms of the
  ambient space; restriction to open subsets; a proper submanifold of codimension `0` is open and
  closed; submanifolds of positive dimension have no isolated points; charts of type (β) sit
  exactly on the boundary of the ambient manifold; injective images of open subsets of `ℝⁿ` in
  `n`-manifolds are open submanifolds; knots are embeddings, invariant under homeomorphisms of
  the ambient space and of the circle; their images are compact, connected and closed, only have
  charts of type (α), miss the boundary, and are exactly the simple closed curves, or the sets
  homeomorphic to the circle, that are proper submanifolds of dimension one; in a Hausdorff
  `3`-manifold a knot is an embedding of the circle in the interior with charts of type (α); a
  manifold with boundary that contains a knot has dimension `3`.
* Locally flat surfaces: a proper surface in a `4`-manifold has an embedded bidisc `D² × D²`
  around each of its points off the boundary, and an embedded half bidisc around each of its
  points on the boundary, meeting it in the core (Remark 2.8 (3)).
* Boundaries: a proper submanifold meets the boundary of the ambient manifold in a proper
  submanifold of the boundary, of one dimension less.
-/

namespace TopManifold

open Set Metric
open scoped Manifold ContDiff

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']

/-! ### Values: the model planes -/

/-- The model `n`-plane of `ℝⁿ` is the whole space. -/
theorem coordPlane_self_eq_univ (n : ℕ) : coordPlane n n = univ :=
  coordPlane_self n

/-- The model `0`-plane of `ℝⁿ` is the origin. -/
theorem coordPlane_zero_eq_singleton (n : ℕ) : coordPlane n 0 = {0} :=
  coordPlane_zero n

/-- The first basis vector of `ℝ²` lies on the model line of `ℝ²`. -/
theorem single_zero_mem_coordPlane_two_one :
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ coordPlane 2 1 := by
  intro i hi
  have : i = 1 := by omega
  subst this
  simp

/-- The second basis vector of `ℝ²` does not lie on the model line of `ℝ²`. -/
theorem single_one_notMem_coordPlane_two_one :
    EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∉ coordPlane 2 1 := by
  intro h
  have := h 1 (by simp)
  simp at this

/-- The model planes increase with their dimension. -/
theorem coordPlane_subset_coordPlane (n : ℕ) {k l : ℕ} (h : k ≤ l) :
    coordPlane n k ⊆ coordPlane n l :=
  coordPlane_mono n h

/-! ### Examples in the closed unit ball -/

/-- The flat disc `x₂ = x₃ = 0` is a proper `2`-dimensional submanifold of the closed unit ball of
`ℝ⁴`. -/
theorem flatDisc_isProperSubmanifold :
    IsProperSubmanifold 4 2 {x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0} :=
  isProperSubmanifold_flatDisc_four_two

/-- The cone on the great circle `x₂ = x₃ = 0` of the unit sphere, the union of the segments from
the origin to its points, is a proper `2`-dimensional submanifold of the closed unit ball of
`ℝ⁴`. -/
theorem cone_greatCircle_isProperSubmanifold :
    IsProperSubmanifold 4 2 {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      ∃ q : EuclideanSpace ℝ (Fin 4), (‖q‖ = 1 ∧ q 2 = 0 ∧ q 3 = 0) ∧
        ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ (p : EuclideanSpace ℝ (Fin 4)) = r • q} := by
  rw [cone_greatCircle_eq]
  exact isProperSubmanifold_flatDisc_four_two

/-- The flat disc has a chart of type (α) at every point of the open unit ball. -/
theorem flatDisc_hasFlatChartAt
    (x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hlt : ‖(x : EuclideanSpace ℝ (Fin 4))‖ < 1) :
    HasFlatChartAt 4 2 {x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0} x := by
  refine ⟨closedBallInteriorChart 4, ?_, ?_⟩
  · rw [closedBallInteriorChart_source]
    exact hlt
  · refine image_source_inter_eq_of_mem_iff _ _ _ (fun y _ => ?_)
    change _ ↔ ∀ i : Fin 4, 2 ≤ (i : ℕ) → (y : EuclideanSpace ℝ (Fin 4)) i = 0
    simp [Fin.forall_fin_succ]

/-- The flat disc has a chart of type (β) at every point of the unit sphere. -/
theorem flatDisc_hasBoundaryChartAt
    (x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (h1 : ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1) :
    HasBoundaryChartAt 4 2 {x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0} x := by
  obtain ⟨Φ, hxs, hx0, hΦ⟩ := exists_closedBall_halfSpaceChart x h1
  refine ⟨by norm_num, Φ, hxs, hx0, image_source_inter_eq_of_mem_iff _ _ _ (fun y hy => ?_)⟩
  change _ ↔ ∀ i : Fin 4, 2 ≤ (i : ℕ) → (Φ y).1 i = 0
  have h2 := hΦ y hy 2 (by decide)
  have h3 := hΦ y hy 3 (by decide)
  simp [Fin.forall_fin_succ, h2, h3]

/-- The flat disc has a chart of type (α) exactly at the points of the open unit ball. -/
theorem flatDisc_hasFlatChartAt_iff (x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    HasFlatChartAt 4 2 {x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0} x ↔
      ‖(x : EuclideanSpace ℝ (Fin 4))‖ < 1 :=
  ⟨fun h => h.norm_lt_one, flatDisc_hasFlatChartAt x⟩

/-- The flat disc has a chart of type (β) exactly at the points of the unit sphere. -/
theorem flatDisc_hasBoundaryChartAt_iff (x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    HasBoundaryChartAt 4 2 {x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0} x ↔
      ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 :=
  ⟨fun h => h.norm_eq_one, flatDisc_hasBoundaryChartAt x⟩

/-- The flat `k`-disc, cut out of the closed unit ball of `ℝⁿ` by the vanishing of the coordinates
of index `≥ k`, is a proper `k`-dimensional submanifold of the ball. -/
theorem flatDisc_isProperSubmanifold_of_le {n k : ℕ} [NeZero n] (hk : k ≤ n) :
    IsProperSubmanifold n k {x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 |
      ∀ j : Fin n, k ≤ (j : ℕ) → (x : EuclideanSpace ℝ (Fin n)) j = 0} :=
  isProperSubmanifold_flatDisc hk

/-- The closed unit ball of `ℝⁿ` is an `n`-manifold with boundary: it is a proper
`n`-dimensional submanifold of itself. -/
theorem closedBall_isProperSubmanifold_univ (n : ℕ) [NeZero n] :
    IsProperSubmanifold n n (univ : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
  isProperSubmanifold_univ_closedBall n

/-! ### Model examples -/

/-- The model `k`-plane is a proper `k`-dimensional submanifold of `ℝⁿ`. -/
theorem coordPlane_isProperSubmanifold {n k : ℕ} [NeZero n] (hk : k ≤ n) :
    IsProperSubmanifold n k (coordPlane n k) :=
  isProperSubmanifold_coordPlane hk

/-- `ℝⁿ` is an `n`-manifold: it is a proper `n`-dimensional submanifold of itself. -/
theorem euclideanSpace_isProperSubmanifold_univ (n : ℕ) [NeZero n] :
    IsProperSubmanifold n n (univ : Set (EuclideanSpace ℝ (Fin n))) :=
  isProperSubmanifold_univ_euclideanSpace n

/-- The closed half-space is an `n`-manifold with boundary: it is a proper `n`-dimensional
submanifold of itself. -/
theorem euclideanHalfSpace_isProperSubmanifold_univ (n : ℕ) [NeZero n] :
    IsProperSubmanifold n n (univ : Set (EuclideanHalfSpace n)) :=
  isProperSubmanifold_univ_euclideanHalfSpace n

/-- The origin is a proper `0`-dimensional submanifold of `ℝ⁴`. -/
theorem singleton_zero_isProperSubmanifold :
    IsProperSubmanifold 4 0 ({0} : Set (EuclideanSpace ℝ (Fin 4))) := by
  have h := isProperSubmanifold_coordPlane (n := 4) (k := 0) (Nat.zero_le 4)
  rwa [coordPlane_zero] at h

/-- The empty set is a proper submanifold of every dimension `k ≤ n`. -/
theorem empty_isProperSubmanifold {n k : ℕ} [NeZero n] (hk : k ≤ n) :
    IsProperSubmanifold n k (∅ : Set M) :=
  isProperSubmanifold_empty hk

/-! ### Examples in the unit sphere -/

/-- The great `k`-sphere, cut out of the unit sphere of `ℝⁿ⁺¹` by the vanishing of the coordinates
of index `> k`, is a proper `k`-dimensional submanifold of the sphere. -/
theorem greatSphere_isProperSubmanifold {n k : ℕ} [NeZero n] (hk : k ≤ n) :
    IsProperSubmanifold n k {x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 |
      ∀ j : Fin (n + 1), k + 1 ≤ (j : ℕ) → (x : EuclideanSpace ℝ (Fin (n + 1))) j = 0} :=
  isProperSubmanifold_greatSphere hk

/-- The great circle `x₂ = x₃ = 0` is a proper `1`-dimensional submanifold of the unit sphere of
`ℝ⁴`. -/
theorem greatCircle_isProperSubmanifold :
    IsProperSubmanifold 3 1 {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0} :=
  isProperSubmanifold_greatCircle

/-- The standard unknot: the map `(a, b) ↦ (a, b, 0, 0)` from the unit circle of `ℝ²` to the unit
sphere of `ℝ⁴` is a locally flat knot, and its image is the great circle `x₂ = x₃ = 0`. -/
theorem greatCircleKnot_isLocallyFlatKnot :
    IsLocallyFlatKnot greatCircleKnot ∧
      (∀ p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (greatCircleKnot p : EuclideanSpace ℝ (Fin 4)) =
          !₂[(p : EuclideanSpace ℝ (Fin 2)) 0, (p : EuclideanSpace ℝ (Fin 2)) 1, 0, 0]) ∧
      range greatCircleKnot = {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0} :=
  ⟨isLocallyFlatKnot_greatCircleKnot, fun _ => rfl, range_greatCircleKnot⟩

/-- The unit sphere of `ℝ⁴` carries a locally flat knot given by `(a, b) ↦ (a, b, 0, 0)`: the
standard unknot, in coordinates. -/
theorem exists_isLocallyFlatKnot_sphere :
    ∃ f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsLocallyFlatKnot f ∧ ∀ p, (f p : EuclideanSpace ℝ (Fin 4)) =
        !₂[(p : EuclideanSpace ℝ (Fin 2)) 0, (p : EuclideanSpace ℝ (Fin 2)) 1, 0, 0] :=
  ⟨greatCircleKnot, isLocallyFlatKnot_greatCircleKnot, fun _ => rfl⟩

/-- Smooth knots are locally flat knots: the parametrization of a smooth knot `K` of a Hausdorff
smooth `3`-manifold, read on the unit circle of `ℝ²`, is a locally flat knot, and its image is the
image of `K`. -/
theorem smoothKnot_isLocallyFlatKnot [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (K : Knot.Link (𝓡 3) M 1) :
    IsLocallyFlatKnot (K.toCircle 0 ∘ Circle.homeomorphEuclideanSphere.symm) ∧
      range (K.toCircle 0 ∘ Circle.homeomorphEuclideanSphere.symm) = K.carrier :=
  ⟨K.isLocallyFlatKnot_toCircle, K.range_toCircle_comp_homeomorphEuclideanSphere_symm⟩

/-- The figure-eight knot `t ↦ ((2 + cos 2t) cos 3t, (2 + cos 2t) sin 3t, sin 4t)` of `ℝ³`, read
on the unit circle of `ℝ²`, is a locally flat knot. -/
theorem figureEight_isLocallyFlatKnot :
    IsLocallyFlatKnot (Knot.figureEight.toCircle 0 ∘ Circle.homeomorphEuclideanSphere.symm) :=
  Knot.figureEight.isLocallyFlatKnot_toCircle

/-! ### Examples with boundary in the interior of the ambient manifold -/

/-- The closed flat disc `‖x‖ ≤ 1`, `x₂ = x₃ = 0` is a `2`-dimensional submanifold of `ℝ⁴`. -/
theorem closedDisc_isSubmanifold :
    IsSubmanifold 4 2 {x : EuclideanSpace ℝ (Fin 4) | ‖x‖ ≤ 1 ∧ x ∈ coordPlane 4 2} :=
  isSubmanifold_closedDisc (by norm_num)

/-- The closed flat disc in `ℝ⁴` has a chart of type (γ) at every point of the unit sphere. -/
theorem closedDisc_hasInteriorBoundaryChartAt (x : EuclideanSpace ℝ (Fin 4)) (h1 : ‖x‖ = 1) :
    HasInteriorBoundaryChartAt 4 2
      {x : EuclideanSpace ℝ (Fin 4) | ‖x‖ ≤ 1 ∧ x ∈ coordPlane 4 2} x := by
  obtain ⟨Φ, hxs, hx0, hΦ⟩ := exists_euclideanSpace_ballChart x h1
  refine ⟨by norm_num, Φ, hxs, hx0, image_source_inter_eq_of_mem_iff _ _ _ (fun y hy => ?_)⟩
  have hj : ∀ j : Fin 4, 2 ≤ (j : ℕ) → j ≠ 0 := by
    intro j hj h0
    rw [h0] at hj
    simp at hj
  constructor
  · rintro ⟨hy1, hy2⟩
    exact ⟨fun j hjk => ((hΦ y hy).2 j (hj j hjk)).2 (hy2 j hjk), ((hΦ y hy).1).2 hy1⟩
  · rintro ⟨hy2, hy1⟩
    exact ⟨((hΦ y hy).1).1 hy1, fun j hjk => ((hΦ y hy).2 j (hj j hjk)).1 (hy2 j hjk)⟩

/-- The closed half-line `0 ≤ y₀` is a `1`-dimensional submanifold of `ℝ¹`. -/
theorem halfLine_isSubmanifold :
    IsSubmanifold 1 1 {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0} :=
  isSubmanifold_halfSpace 1

/-- The end point of the closed half-line `0 ≤ y₀` of `ℝ¹` has a chart of type (γ). -/
theorem halfLine_hasInteriorBoundaryChartAt :
    HasInteriorBoundaryChartAt 1 1 {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0} 0 := by
  refine ⟨by norm_num, OpenPartialHomeomorph.refl _, mem_univ _, by simp, ?_⟩
  simp [coordPlane_self]

/-- The model half-plane `y ∈ coordPlane n k`, `0 ≤ y₀` is a `k`-dimensional submanifold of
`ℝⁿ`. -/
theorem halfPlane_isSubmanifold {n k : ℕ} [NeZero n] (hk0 : 0 < k) (hk : k ≤ n) :
    IsSubmanifold n k {y : EuclideanSpace ℝ (Fin n) | y ∈ coordPlane n k ∧ 0 ≤ y 0} :=
  isSubmanifold_halfPlane hk0 hk

/-- The punctured model plane is a `2`-dimensional submanifold of `ℝ⁴`. -/
theorem puncturedPlane_isSubmanifold : IsSubmanifold 4 2 (coordPlane 4 2 \ {0}) :=
  isSubmanifold_coordPlane_diff_singleton (by norm_num)

/-! ### Dimension zero -/

/-- In an ambient manifold of dimension `0` the submanifolds have dimension `0`, and their points
are isolated points of the ambient space: a chart onto an open subset of the one-point space `ℝ⁰`
has a single point in its source.  Conversely every set of isolated points is such a
submanifold. -/
theorem isSubmanifold_zero_iff {k : ℕ} {S : Set M} :
    IsSubmanifold 0 k S ↔
      IsTopologicalManifold 0 M ∧ k = 0 ∧ ∀ x ∈ S, IsOpen ({x} : Set M) := by
  constructor
  · rintro ⟨hM, hk, h⟩
    refine ⟨hM, Nat.le_zero.1 hk, fun x hx => ?_⟩
    rcases h x hx with ⟨Φ, hxs, -⟩ | ⟨hn, -⟩
    · have hsrc : Φ.source = {x} :=
        Set.eq_singleton_iff_unique_mem.2
          ⟨hxs, fun y hy => Φ.injOn hy hxs (Subsingleton.elim _ _)⟩
      rw [← hsrc]
      exact Φ.open_source
    · exact absurd rfl hn.out
  · rintro ⟨hM, rfl, h⟩
    refine ⟨hM, le_rfl, fun x hx => Or.inl ?_⟩
    let Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 0)) :=
      { toFun := fun _ => 0
        invFun := fun _ => x
        source := {x}
        target := univ
        map_source' := fun _ _ => mem_univ _
        map_target' := fun _ _ => rfl
        left_inv' := fun y hy => hy.symm
        right_inv' := fun y _ => Subsingleton.elim _ _
        open_source := h x hx
        open_target := isOpen_univ
        continuousOn_toFun := continuous_const.continuousOn
        continuousOn_invFun := continuous_const.continuousOn }
    refine ⟨Φ, rfl, ?_⟩
    ext y
    simp only [coordPlane_self, inter_univ]
    exact ⟨fun _ => mem_univ _, fun _ => ⟨x, ⟨rfl, hx⟩, Subsingleton.elim _ _⟩⟩

/-- A one-point space, the `0`-manifold with one point, is a submanifold of itself of dimension
`0`. -/
theorem univ_isSubmanifold_zero_unit : IsSubmanifold 0 0 (univ : Set Unit) :=
  isSubmanifold_zero_iff.2 ⟨isTopologicalManifold_zero_iff.2 ⟨inferInstance, inferInstance⟩, rfl,
    fun _ _ => isOpen_discrete _⟩

/-- Every subset of a countable discrete space, a `0`-manifold, is a submanifold of dimension
`0`. -/
theorem isSubmanifold_zero_of_discreteTopology [DiscreteTopology M] [Countable M] (S : Set M) :
    IsSubmanifold 0 0 S :=
  isSubmanifold_zero_iff.2 ⟨isTopologicalManifold_zero_iff.2 ⟨inferInstance, inferInstance⟩, rfl,
    fun _ _ => isOpen_discrete _⟩

/-- The rationals are no submanifold of a manifold of dimension `0`: none of their points is
isolated. -/
theorem rat_univ_not_isSubmanifold_zero : ¬ IsSubmanifold 0 0 (univ : Set ℚ) := fun h =>
  not_isOpen_singleton (0 : ℚ) ((isSubmanifold_zero_iff.1 h).2.2 0 (mem_univ 0))

/-- A point of `ℝⁿ` is a submanifold of dimension `0`, for every `n`, `n = 0` included. -/
theorem singleton_isSubmanifold_zero (n : ℕ) :
    IsSubmanifold n 0 ({0} : Set (EuclideanSpace ℝ (Fin n))) := by
  refine ⟨isTopologicalManifold_euclideanSpace, Nat.zero_le n,
    fun x _ => Or.inl ⟨OpenPartialHomeomorph.refl _, mem_univ _, ?_⟩⟩
  simp [coordPlane_zero]

/-! ### Non-examples -/

/-- A point is not a surface in `ℝ⁴`. -/
theorem singleton_zero_not_isSubmanifold :
    ¬ IsSubmanifold 4 2 ({0} : Set (EuclideanSpace ℝ (Fin 4))) :=
  not_isSubmanifold_singleton (by norm_num) 0

/-- A point of any space is not a submanifold of positive dimension. -/
theorem singleton_not_isSubmanifold {n k : ℕ} [NeZero n] (hk : 0 < k) (x : M) :
    ¬ IsSubmanifold n k ({x} : Set M) :=
  not_isSubmanifold_singleton hk x

/-- The punctured model plane is not a proper submanifold of `ℝ⁴`: it is not closed. -/
theorem puncturedPlane_not_isProperSubmanifold :
    ¬ IsProperSubmanifold 4 2 (coordPlane 4 2 \ {0}) :=
  not_isProperSubmanifold_coordPlane_diff_singleton (by norm_num)

/-- The closed flat disc `‖x‖ ≤ 1`, `x₂ = x₃ = 0` is not a proper submanifold of `ℝ⁴`: it is
closed, but the points of its boundary circle only have charts of type (γ). -/
theorem closedDisc_not_isProperSubmanifold :
    ¬ IsProperSubmanifold 4 2 {x : EuclideanSpace ℝ (Fin 4) | ‖x‖ ≤ 1 ∧ x ∈ coordPlane 4 2} :=
  not_isProperSubmanifold_closedDisc

/-- The closed half-line `0 ≤ y₀` is not a proper submanifold of `ℝ¹`: its end point only has a
chart of type (γ). -/
theorem halfLine_not_isProperSubmanifold :
    ¬ IsProperSubmanifold 1 1 {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0} :=
  not_isProperSubmanifold_halfSpace 1

/-- The closed half-space `0 ≤ y₀` is not a proper submanifold of `ℝⁿ`. -/
theorem halfSpace_not_isProperSubmanifold (n : ℕ) [NeZero n] :
    ¬ IsProperSubmanifold n n {y : EuclideanSpace ℝ (Fin n) | 0 ≤ y 0} :=
  not_isProperSubmanifold_halfSpace n

/-- A proper submanifold of dimension `0` misses the boundary: its points only have charts of
type (α), so a point of the bounding hyperplane of the half-space is not one. -/
theorem singleton_zero_not_isProperSubmanifold_halfSpace (n : ℕ) [NeZero n] :
    ¬ IsProperSubmanifold n 0 ({⟨0, le_rfl⟩} : Set (EuclideanHalfSpace n)) := by
  intro h
  have hb : (⟨0, le_rfl⟩ : EuclideanHalfSpace n) ∈ boundary n (EuclideanHalfSpace n) :=
    ⟨OpenPartialHomeomorph.refl _, mem_univ _, rfl⟩
  rcases h.2.2 _ rfl with hα | hβ
  · exact hα.notMem_boundary hb
  · exact lt_irrefl 0 hβ.1

/-- There is no submanifold of dimension larger than that of the ambient manifold. -/
theorem not_isSubmanifold_of_lt {n k : ℕ} (h : n < k) (S : Set M) :
    ¬ IsSubmanifold n k S :=
  fun hS => absurd hS.2.1 (not_le.2 h)

/-- Submanifolds live in manifolds only: the rationals are no manifold of dimension `0`, so not
even the empty set is a submanifold of dimension `0` of them. -/
theorem empty_not_isSubmanifold_zero_rat : ¬ IsSubmanifold 0 0 (∅ : Set ℚ) := fun h => by
  have := h.1.discreteTopology
  exact not_isOpen_singleton (0 : ℚ) (isOpen_discrete _)

/-- A space is an `n`-manifold, possibly with boundary, exactly when it is an `n`-dimensional
submanifold of itself; the points of the boundary have charts of type (β). -/
theorem isSubmanifold_univ_iff {n : ℕ} :
    IsSubmanifold n n (univ : Set M) ↔ IsTopologicalManifold n M := by
  refine ⟨fun h => h.1, fun h => ⟨h, le_rfl, fun x _ => ?_⟩⟩
  rcases h.2.2 x with ⟨Φ, hΦ⟩ | ⟨hn, Φ, hΦ, h0⟩
  · exact Or.inl ⟨Φ, hΦ, by rw [coordPlane_self, inter_univ, inter_univ,
      Φ.image_source_eq_target]⟩
  · have hu : {y : EuclideanHalfSpace n | y.1 ∈ coordPlane n n} = univ := by
      rw [coordPlane_self]
      simp
    exact Or.inr ⟨hn, Or.inl ⟨Nat.pos_of_ne_zero hn.out, Φ, hΦ, h0,
      by rw [hu, inter_univ, inter_univ, Φ.image_source_eq_target]⟩⟩

/-- The empty set is a submanifold of every dimension `k ≤ n` of an `n`-manifold. -/
theorem empty_isSubmanifold {n k : ℕ} (hM : IsTopologicalManifold n M) (hk : k ≤ n) :
    IsSubmanifold n k (∅ : Set M) :=
  ⟨hM, hk, fun _ hx => absurd hx (notMem_empty _)⟩

/-- A constant map of the circle is not a locally flat knot: it is not injective. -/
theorem const_not_isLocallyFlatKnot (x : M) :
    ¬ IsLocallyFlatKnot fun _ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 => x := by
  intro h
  have h1 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by simp
  have h2 : EuclideanSpace.single (0 : Fin 2) (-1 : ℝ) ∈
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by simp
  have heq := h.1.injective (a₁ := ⟨_, h1⟩) (a₂ := ⟨_, h2⟩) rfl
  have h0 := congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
    (p : EuclideanSpace ℝ (Fin 2)) 0) heq
  simp at h0
  linarith

/-- The map `(a, b) ↦ (b / a, 0, 0)` from the unit circle of `ℝ²` to `ℝ³` has the straight line
`coordPlane 3 1`, a proper `1`-dimensional submanifold of `ℝ³`, as its image; but it is not a
locally flat knot: it takes the same value at opposite points, so it is not a homeomorphism onto
its image. -/
theorem slopeMap_not_isLocallyFlatKnot
    (f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 3))
    (hf : ∀ p, f p =
      !₂[(p : EuclideanSpace ℝ (Fin 2)) 1 / (p : EuclideanSpace ℝ (Fin 2)) 0, 0, 0]) :
    range f = coordPlane 3 1 ∧ ¬ IsLocallyFlatKnot f := by
  refine ⟨?_, fun h => ?_⟩
  · ext y
    constructor
    · rintro ⟨p, rfl⟩ i hi
      rw [hf]
      fin_cases i
      · simp at hi
      · simp
      · simp
    · intro hy
      have hmem : (!₂[Real.cos (Real.arctan (y 0)), Real.sin (Real.arctan (y 0))] :
          EuclideanSpace ℝ (Fin 2)) ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
        simp [Fin.sum_univ_two]
      refine ⟨⟨_, hmem⟩, ?_⟩
      rw [hf]
      ext i
      fin_cases i
      · simp [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
      · simpa using (hy 1 (by simp)).symm
      · simpa using (hy 2 (by simp)).symm
  · have h1 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
        sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by simp
    have h2 : EuclideanSpace.single (0 : Fin 2) (-1 : ℝ) ∈
        sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by simp
    have heq := h.1.injective (a₁ := ⟨_, h1⟩) (a₂ := ⟨_, h2⟩) (by rw [hf, hf]; simp)
    have h0 := congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
      (p : EuclideanSpace ℝ (Fin 2)) 0) heq
    simp at h0
    linarith

/-- The inclusion of the unit circle in the plane is a homeomorphism onto its image, but it is not
a locally flat knot: the plane is not a `3`-manifold. -/
theorem subtypeVal_not_isLocallyFlatKnot :
    Topology.IsEmbedding (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      EuclideanSpace ℝ (Fin 2)) ∧
    ¬ IsLocallyFlatKnot (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      EuclideanSpace ℝ (Fin 2)) := by
  refine ⟨Topology.IsEmbedding.subtypeVal, fun h => ?_⟩
  have h1 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by simp
  obtain ⟨Φ, hxs, -⟩ := h.isKnotImage_range.hasFlatChartAt (mem_range_self ⟨_, h1⟩)
  have hfin := Brouwer.finrank_eq_of_mem_source (𝓡 2) (𝓡 3)
    (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 2))) Φ (mem_univ _) hxs
  simp at hfin

/-- No locally flat knot has a straight line of `ℝ³` as its image: the image of a knot is
compact. -/
theorem range_ne_coordPlane_of_isLocallyFlatKnot
    {f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 3)}
    (h : IsLocallyFlatKnot f) : range f ≠ coordPlane 3 1 :=
  fun hr => not_isKnotImage_coordPlane (hr ▸ h.isKnotImage_range)

/-- No locally flat knot in the closed unit ball of `ℝ³` has the equator `x₂ = 0` of the unit
sphere as its image: the equator lies in the boundary of the ball. -/
theorem range_ne_equator_of_isLocallyFlatKnot
    {f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsLocallyFlatKnot f) :
    range f ≠ {x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
      (x : EuclideanSpace ℝ (Fin 3)) 2 = 0 ∧ ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} := by
  intro hr
  have hK := h.isKnotImage_range
  rw [hr] at hK
  have h1 : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by simp
  have hmem : (⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by
      rw [mem_closedBall_zero_iff, h1]⟩ : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ∈
      {x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        (x : EuclideanSpace ℝ (Fin 3)) 2 = 0 ∧ ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} := by
    refine ⟨?_, h1⟩
    simp
  refine disjoint_left.1 hK.disjoint_boundary hmem ?_
  rw [boundary_closedBall]
  exact h1

/-- The diameter `x₁ = x₂ = 0` of the closed unit ball of `ℝ³` is a proper `1`-dimensional
submanifold of the ball. -/
theorem flatArc_isProperSubmanifold :
    IsProperSubmanifold 3 1 {x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
      ∀ j : Fin 3, 1 ≤ (j : ℕ) → (x : EuclideanSpace ℝ (Fin 3)) j = 0} :=
  isProperSubmanifold_flatDisc (by norm_num)

/-- No locally flat knot in the closed unit ball of `ℝ³` has the diameter `x₁ = x₂ = 0` as its
image: the diameter is an arc, not a circle. -/
theorem range_ne_flatArc_of_isLocallyFlatKnot
    {f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsLocallyFlatKnot f) :
    range f ≠ {x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
      ∀ j : Fin 3, 1 ≤ (j : ℕ) → (x : EuclideanSpace ℝ (Fin 3)) j = 0} :=
  fun hr => not_isKnotImage_flatArc (hr ▸ h.isKnotImage_range)

/-! ### Properties -/

/-- A proper submanifold is a submanifold. -/
theorem isSubmanifold_of_isProperSubmanifold {n k : ℕ} [NeZero n] {S : Set M}
    (h : IsProperSubmanifold n k S) (hM : IsTopologicalManifold n M) : IsSubmanifold n k S :=
  h.isSubmanifold hM

/-- A proper submanifold is a closed subset. -/
theorem isClosed_of_isProperSubmanifold {n k : ℕ} [NeZero n] {S : Set M}
    (h : IsProperSubmanifold n k S) : IsClosed S :=
  h.2.1

/-- Being a submanifold of a given dimension is invariant under homeomorphisms of the ambient
space. -/
theorem isSubmanifold_image_iff (e : M ≃ₜ M') {n k : ℕ} {S : Set M} :
    IsSubmanifold n k (e '' S) ↔ IsSubmanifold n k S :=
  isSubmanifold_image_homeomorph e

/-- Being a proper submanifold of a given dimension is invariant under homeomorphisms of the
ambient space. -/
theorem isProperSubmanifold_image_iff (e : M ≃ₜ M') {n k : ℕ} [NeZero n] {S : Set M} :
    IsProperSubmanifold n k (e '' S) ↔ IsProperSubmanifold n k S :=
  isProperSubmanifold_image_homeomorph e

/-- The part of a submanifold inside an open subset of the ambient space is a submanifold. -/
theorem isSubmanifold_inter_of_isOpen {n k : ℕ} {S W : Set M}
    (h : IsSubmanifold n k S) (hW : IsOpen W) : IsSubmanifold n k (S ∩ W) :=
  h.inter_isOpen hW

/-- A proper submanifold of codimension `0` is open and closed in the ambient space. -/
theorem isClopen_of_isProperSubmanifold_self {n : ℕ} [NeZero n] {S : Set M}
    (h : IsProperSubmanifold n n S) : IsClopen S :=
  h.isClopen_of_codim_zero

/-- In a connected space, a non-empty proper submanifold of codimension `0` is the whole
space. -/
theorem eq_univ_of_isProperSubmanifold_self {n : ℕ} [NeZero n] [PreconnectedSpace M] {S : Set M}
    (h : IsProperSubmanifold n n S) (hne : S.Nonempty) : S = univ :=
  h.eq_univ hne

/-- A submanifold of positive dimension has no isolated point: each of its points has a
companion. -/
theorem exists_ne_of_isSubmanifold {n k : ℕ} {S : Set M} (h : IsSubmanifold n k S)
    (hk : 0 < k) {x : M} (hx : x ∈ S) : ∃ y ∈ S, y ≠ x :=
  h.exists_ne hk hx

/-- In `ℝⁿ`, a manifold without boundary, there are no charts of type (β). -/
theorem not_hasBoundaryChartAt_of_euclideanSpace {n : ℕ} [NeZero n] (k : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    ¬ HasBoundaryChartAt n k S x :=
  not_hasBoundaryChartAt_of_mem_source (OpenPartialHomeomorph.refl _) (mem_univ x) k S

/-- A proper submanifold of `ℝⁿ` has a chart of type (α) at each of its points. -/
theorem hasFlatChartAt_of_isProperSubmanifold_euclideanSpace {n k : ℕ} [NeZero n]
    {S : Set (EuclideanSpace ℝ (Fin n))} (h : IsProperSubmanifold n k S)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) : HasFlatChartAt n k S x :=
  h.hasFlatChartAt_of_boundary_eq_empty boundary_euclideanSpace hx

/-- A proper submanifold of `ℝⁿ` has no chart of type (β): such a chart takes its point to the
bounding hyperplane, and `ℝⁿ` has no boundary. -/
theorem not_hasBoundaryChartAt_of_isProperSubmanifold_euclideanSpace {n k : ℕ} [NeZero n]
    {S : Set (EuclideanSpace ℝ (Fin n))} (_h : IsProperSubmanifold n k S)
    (x : EuclideanSpace ℝ (Fin n)) : ¬ HasBoundaryChartAt n k S x :=
  not_hasBoundaryChartAt_of_euclideanSpace k S x

/-- A proper submanifold has its charts of type (β) exactly at its points on the boundary of the
ambient space, and its charts of type (α) exactly at its other points. -/
theorem hasBoundaryChartAt_iff_mem_boundary_of_isProperSubmanifold {n k : ℕ} [NeZero n]
    {S : Set M} (h : IsProperSubmanifold n k S) {x : M} (hx : x ∈ S) :
    (HasBoundaryChartAt n k S x ↔ x ∈ boundary n M) ∧
      (HasFlatChartAt n k S x ↔ x ∉ boundary n M) :=
  ⟨h.hasBoundaryChartAt_iff_mem_boundary hx, h.hasFlatChartAt_iff_notMem_boundary hx⟩

/-- A proper submanifold of the closed unit ball of `ℝⁿ` has its charts of type (β) exactly at
its points on the unit sphere. -/
theorem hasBoundaryChartAt_iff_norm_eq_one_of_isProperSubmanifold {n k : ℕ} [NeZero n]
    {S : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)} (h : IsProperSubmanifold n k S)
    {x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1} (hx : x ∈ S) :
    HasBoundaryChartAt n k S x ↔ ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  rw [h.hasBoundaryChartAt_iff_mem_boundary hx, boundary_closedBall]
  rfl

/-- A proper submanifold of a manifold with boundary, modelled on the closed half-space, has its
charts of type (β) exactly at its points on the boundary of the manifold. -/
theorem hasBoundaryChartAt_iff_isBoundaryPoint_of_isProperSubmanifold {n k : ℕ} [NeZero n]
    [ChartedSpace (EuclideanHalfSpace n) M] {S : Set M} (h : IsProperSubmanifold n k S)
    {x : M} (hx : x ∈ S) : HasBoundaryChartAt n k S x ↔ (𝓡∂ n).IsBoundaryPoint x := by
  rw [h.hasBoundaryChartAt_iff_mem_boundary hx, boundary_eq_modelBoundary]
  rfl

/-- The image of an open subset of `ℝⁿ` under a continuous injective map into a manifold of
dimension `n`, with or without boundary, is open, and it is a submanifold of dimension `n`. -/
theorem isSubmanifold_image_of_injOn {n : ℕ} [NeZero n] [ChartedSpace (EuclideanHalfSpace n) M]
    [SecondCountableTopology M] [T2Space M]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin n) → M}
    (hf : ContinuousOn f U) (hinj : InjOn f U) :
    IsOpen (f '' U) ∧ IsSubmanifold n n (f '' U) :=
  isSubmanifold_image_of_continuousOn_of_injOn
    (fun q => ⟨chartAt (EuclideanHalfSpace n) q, mem_chart_source _ q⟩) hU hf hinj

/-- A locally flat knot is a homeomorphism onto its image; in particular it is continuous and
injective. -/
theorem isEmbedding_of_isLocallyFlatKnot {f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → M}
    (h : IsLocallyFlatKnot f) :
    Topology.IsEmbedding f ∧ Continuous f ∧ Function.Injective f :=
  ⟨h.1, h.continuous, h.injective⟩

/-- The image of a locally flat knot is compact. -/
theorem isCompact_range_of_isLocallyFlatKnot {f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → M}
    (h : IsLocallyFlatKnot f) : IsCompact (range f) :=
  h.isKnotImage_range.isCompact

/-- The image of a locally flat knot is connected. -/
theorem isConnected_range_of_isLocallyFlatKnot
    {f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → M} (h : IsLocallyFlatKnot f) :
    IsConnected (range f) :=
  h.isKnotImage_range.isConnected

/-- The image of a locally flat knot is closed in the ambient space. -/
theorem isClosed_range_of_isLocallyFlatKnot {f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → M}
    (h : IsLocallyFlatKnot f) : IsClosed (range f) :=
  h.isKnotImage_range.isClosed

/-- The image of a locally flat knot is a proper `1`-dimensional submanifold of a `3`-manifold. -/
theorem isProperSubmanifold_range_of_isLocallyFlatKnot
    {f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → M} (h : IsLocallyFlatKnot f) :
    IsProperSubmanifold 3 1 (range f) :=
  h.2

/-- The image of a locally flat knot is homeomorphic to the unit circle. -/
theorem nonempty_homeomorph_circle_of_isLocallyFlatKnot
    {f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → M} (h : IsLocallyFlatKnot f) :
    Nonempty (range f ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  h.isKnotImage_range.2

/-- A set is the image of a locally flat knot if and only if it is a proper `1`-dimensional
submanifold that is homeomorphic to the unit circle: the knot as a subset. -/
theorem exists_isLocallyFlatKnot_range_eq_iff {K : Set M} :
    (∃ f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → M, IsLocallyFlatKnot f ∧ range f = K) ↔
      IsProperSubmanifold 3 1 K ∧ Nonempty (K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  isKnotImage_iff_exists_isLocallyFlatKnot.symm

/-- Being a locally flat knot is invariant under homeomorphisms of the ambient space. -/
theorem isLocallyFlatKnot_homeomorph_comp_iff (e : M ≃ₜ M')
    {f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → M} :
    IsLocallyFlatKnot (e ∘ f) ↔ IsLocallyFlatKnot f :=
  isLocallyFlatKnot_homeomorph_comp e

/-- Being a locally flat knot does not depend on the parametrization: a knot may be precomposed
with any homeomorphism of the circle, for instance one that reverses its direction. -/
theorem isLocallyFlatKnot_comp_homeomorph_iff
    (φ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    {f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → M} :
    IsLocallyFlatKnot (f ∘ φ) ↔ IsLocallyFlatKnot f :=
  isLocallyFlatKnot_comp_homeomorph φ

/-- The image of a locally flat knot has a chart of type (α) at each of its points: a circle has
no end points. -/
theorem hasFlatChartAt_of_isLocallyFlatKnot {f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → M}
    (h : IsLocallyFlatKnot f) (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    HasFlatChartAt 3 1 (range f) (f p) :=
  h.isKnotImage_range.hasFlatChartAt (mem_range_self p)

/-- A locally flat knot does not meet the boundary of the ambient space. -/
theorem disjoint_boundary_of_isLocallyFlatKnot {f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → M}
    (h : IsLocallyFlatKnot f) : Disjoint (range f) (boundary 3 M) :=
  h.isKnotImage_range.disjoint_boundary

/-- A locally flat knot lives in a `3`-manifold only: if a manifold with boundary of dimension `n`
contains a locally flat knot, then `n = 3`. -/
theorem eq_three_of_isLocallyFlatKnot {n : ℕ} [NeZero n] [ChartedSpace (EuclideanHalfSpace n) M]
    {f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → M} (h : IsLocallyFlatKnot f) : n = 3 := by
  have h1 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by simp
  obtain ⟨Φ, hxs, -⟩ := h.isKnotImage_range.hasFlatChartAt (mem_range_self ⟨_, h1⟩)
  have hfin := Brouwer.finrank_eq_of_mem_source (𝓡∂ n) (𝓡 3)
    (chartAt (EuclideanHalfSpace n) (f ⟨_, h1⟩)) Φ (mem_chart_source _ _) hxs
  simpa using hfin

/-- In a `3`-manifold, a locally flat knot is the same as an embedding of the circle whose image
is a `1`-dimensional submanifold, proper or not. -/
theorem isLocallyFlatKnot_iff_isEmbedding_and_isSubmanifold (hM : IsTopologicalManifold 3 M)
    {f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → M} :
    IsLocallyFlatKnot f ↔ Topology.IsEmbedding f ∧ IsSubmanifold 3 1 (range f) :=
  have := hM.t2Space
  ⟨fun h => ⟨h.1, h.2.isSubmanifold hM⟩, fun h =>
    ⟨h.1, ((isKnotImage_iff_isSubmanifold hM).2 ⟨h.2, ⟨h.1.toHomeomorph.symm⟩⟩).1⟩⟩

/-- The source's notion in a `3`-manifold.  Let `M` be a Hausdorff `3`-manifold with boundary,
modelled on the closed half-space.  A map `f` from the circle to `M` is a locally flat knot if and
only if it is a homeomorphism onto its image and each point of the image is an interior point of
`M` at which the image has a chart of type (α). -/
theorem isLocallyFlatKnot_iff_of_chartedSpace [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] {f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → M} :
    IsLocallyFlatKnot f ↔ Topology.IsEmbedding f ∧
      ∀ p, (𝓡∂ 3).IsInteriorPoint (f p) ∧ HasFlatChartAt 3 1 (range f) (f p) := by
  constructor
  · intro h
    refine ⟨h.1, fun p => ⟨?_, h.isKnotImage_range.hasFlatChartAt (mem_range_self p)⟩⟩
    have hd := h.isKnotImage_range.disjoint_boundary
    rw [boundary_eq_modelBoundary] at hd
    have hb : ¬ (𝓡∂ 3).IsBoundaryPoint (f p) := fun hb =>
      Set.disjoint_left.1 hd (mem_range_self p) hb
    exact ((𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint (f p)).resolve_right hb
  · rintro ⟨he, hp⟩
    refine ⟨he, by norm_num, (isCompact_range he.continuous).isClosed, ?_⟩
    rintro x ⟨p, rfl⟩
    exact Or.inl (hp p).2

/-- The image of a locally flat knot is a simple closed curve: the image of an embedding of the
circle `Circle`. -/
theorem isSimpleClosedCurve_range_of_isLocallyFlatKnot
    {f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → M} (h : IsLocallyFlatKnot f) :
    Surface.IsSimpleClosedCurve (range f) :=
  h.isKnotImage_range.isSimpleClosedCurve

/-- The images of the locally flat knots are the simple closed curves that are proper
`1`-dimensional submanifolds. -/
theorem exists_isLocallyFlatKnot_range_eq_iff_isSimpleClosedCurve {K : Set M} :
    (∃ f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → M, IsLocallyFlatKnot f ∧ range f = K) ↔
      IsProperSubmanifold 3 1 K ∧ Surface.IsSimpleClosedCurve K :=
  isKnotImage_iff_exists_isLocallyFlatKnot.symm.trans isKnotImage_iff_isSimpleClosedCurve

/-! ### Points of type (γ) -/

/-- A point of a proper submanifold has no chart of type (γ): a point of a set is not at once of
type (α) and of type (γ), and a point with a chart of type (γ) has none of type (β). -/
theorem not_hasInteriorBoundaryChartAt_of_isProperSubmanifold {n k : ℕ} [NeZero n] {S : Set M}
    (h : IsProperSubmanifold n k S) {x : M} (hx : x ∈ S) :
    ¬ HasInteriorBoundaryChartAt n k S x :=
  h.not_hasInteriorBoundaryChartAt hx

/-- The source's notion in its setting: the proper submanifolds of an `n`-manifold are its closed
submanifolds without points of type (γ). -/
theorem isProperSubmanifold_iff_isSubmanifold {n k : ℕ} [NeZero n]
    (hM : IsTopologicalManifold n M) {S : Set M} :
    IsProperSubmanifold n k S ↔ IsSubmanifold n k S ∧ IsClosed S ∧
      ∀ x ∈ S, ¬ HasInteriorBoundaryChartAt n k S x :=
  ⟨fun h => ⟨h.isSubmanifold hM, h.2.1, fun _ => h.not_hasInteriorBoundaryChartAt⟩,
    fun ⟨h, hc, hγ⟩ => ⟨h.2.1, hc, fun x hx => (h.2.2 x hx).imp_right
      fun ⟨_, hx'⟩ => hx'.resolve_right (hγ x hx)⟩⟩

/-- The model half-plane `y ∈ coordPlane n k`, `0 ≤ y₀` is not a proper submanifold of `ℝⁿ`,
although it is a closed submanifold: its edge lies in the interior of `ℝⁿ`. -/
theorem halfPlane_not_isProperSubmanifold {n k : ℕ} [NeZero n] (hk : 0 < k) :
    ¬ IsProperSubmanifold n k {y : EuclideanSpace ℝ (Fin n) | y ∈ coordPlane n k ∧ 0 ≤ y 0} :=
  not_isProperSubmanifold_halfPlane hk

/-! ### Locally flat surfaces in `4`-manifolds (Remark 2.8 (3)) -/

/-- Remark 2.8 (3) (a).  Let `F` be a proper `2`-dimensional submanifold of `M` and `x` a point of
`F` off the boundary of `M`.  Then there is a topological embedding `φ` of the bidisc `D² × D²`
in the complement of the boundary with `φ (D² × D²) ∩ F = φ (D² × {0})`, and `x` lies on
`φ (D² × {0})`. -/
theorem exists_bidisc_of_isProperSubmanifold {F : Set M} (h : IsProperSubmanifold 4 2 F) {x : M}
    (hx : x ∈ F) (hxb : x ∉ boundary 4 M) :
    ∃ φ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M,
      Topology.IsEmbedding φ ∧ range φ ⊆ (boundary 4 M)ᶜ ∧
        range φ ∩ F = φ '' {p | (p.2 : EuclideanSpace ℝ (Fin 2)) = 0} ∧
        x ∈ φ '' {p | (p.2 : EuclideanSpace ℝ (Fin 2)) = 0} := by
  obtain ⟨φ, hφ, hb, hF, h0⟩ :=
    ((h.hasFlatChartAt_iff_notMem_boundary hx).2 hxb).exists_isEmbedding_bidisc (k := 2) (m := 2) hx
  refine ⟨φ, hφ, ?_, ?_, ⟨_, rfl, h0⟩⟩
  · rintro _ ⟨p, rfl⟩
    exact hb p
  · ext y
    constructor
    · rintro ⟨⟨p, rfl⟩, hy⟩
      exact ⟨p, (hF p).1 hy, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨mem_range_self p, (hF p).2 hp⟩

/-- Remark 2.8 (3) (b).  Let `F` be a proper `2`-dimensional submanifold of `M` and `x` a point of
`F` on the boundary of `M`.  Then there is a topological embedding `φ` of the half bidisc
`D²₊ × D²`, where `D²₊` is the half `u₀ ≥ 0` of the disc, with `φ (D²₊ × D²) ∩ F = φ (D²₊ × {0})`
and `φ (D²₊ × D²) ∩ ∂M = φ ({u₀ = 0} × D²)`, and `x` lies on `φ (D²₊ × {0})`. -/
theorem exists_halfBidisc_of_isProperSubmanifold {F : Set M} (h : IsProperSubmanifold 4 2 F)
    {x : M} (hx : x ∈ F) (hxb : x ∈ boundary 4 M) :
    ∃ φ : {u : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 //
          0 ≤ (u : EuclideanSpace ℝ (Fin 2)) 0} ×
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M,
      Topology.IsEmbedding φ ∧
        range φ ∩ F = φ '' {p | (p.2 : EuclideanSpace ℝ (Fin 2)) = 0} ∧
        range φ ∩ boundary 4 M = φ '' {p | ((p.1 : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
          EuclideanSpace ℝ (Fin 2)) 0 = 0} ∧
        x ∈ φ '' {p | (p.2 : EuclideanSpace ℝ (Fin 2)) = 0} := by
  obtain ⟨φ, hφ, hF, hb, h0⟩ :=
    ((h.hasBoundaryChartAt_iff_mem_boundary hx).2 hxb).exists_isEmbedding_halfBidisc
      (k := 2) (m := 2) hx
  refine ⟨φ, hφ, ?_, ?_, ⟨_, rfl, h0⟩⟩
  · ext y
    constructor
    · rintro ⟨⟨p, rfl⟩, hy⟩
      exact ⟨p, (hF p).1 hy, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨mem_range_self p, (hF p).2 hp⟩
  · ext y
    constructor
    · rintro ⟨⟨p, rfl⟩, hy⟩
      exact ⟨p, (hb p).1 hy, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨mem_range_self p, (hb p).2 hp⟩

/-! ### The boundary of a proper submanifold -/

/-- The boundary of a proper submanifold is a proper submanifold of the boundary: a proper
submanifold of dimension `k + 1` of an `(n + 1)`-manifold meets the boundary of the manifold in a
proper submanifold of dimension `k` of the boundary. -/
theorem preimage_boundary_isProperSubmanifold {n k : ℕ} [NeZero n] {S : Set M}
    (h : IsProperSubmanifold (n + 1) (k + 1) S) :
    IsProperSubmanifold n k (Subtype.val ⁻¹' S : Set (boundary (n + 1) M)) :=
  h.preimage_boundary

/-! ### Codimension and dimension zero -/

/-- A submanifold of dimension smaller than that of the ambient manifold has empty interior: it
contains no non-empty open subset of the ambient manifold. -/
theorem interior_eq_empty_of_isSubmanifold {n k : ℕ} [NeZero n] {S : Set M}
    (h : IsSubmanifold n k S) (hk : k < n) : interior S = ∅ :=
  h.interior_eq_empty hk

/-- A proper submanifold of dimension zero does not meet the boundary of the ambient manifold. -/
theorem disjoint_boundary_of_isProperSubmanifold_zero {n : ℕ} [NeZero n] {S : Set M}
    (h : IsProperSubmanifold n 0 S) : Disjoint S (boundary n M) :=
  h.disjoint_boundary_of_dim_zero

end TopManifold
