/-
Tests for slice discs and topologically slice knots.
-/
import Canon.TopManifold.SliceDisc
import Canon.Lemmas.TopManifold.SliceDiscBasic
import Canon.Lemmas.TopManifold.SmoothLink
import Canon.Lemmas.TopManifold.SpunDisc

/-!
# Tests for slice discs and topologically slice knots

* Example: the flat disc `x₂ = x₃ = 0` in the closed unit ball of `ℝ⁴` is a slice disc of the
  great circle that it cuts out of the unit sphere; so this circle, the standard unknot, is
  topologically slice, also in the form in which the Fox–Milnor theorem for knots in the
  `3`-sphere speaks of it.
* Non-examples: the empty set is not topologically slice; the flat disc is a slice disc neither of
  the empty set nor of a point; a plane in `ℝ⁴`, although a proper submanifold, is not a slice
  disc of anything; the flat disc of radius `1/2` and discs inside the unit sphere are not slice
  discs in the closed unit ball, and the circle of radius `1/2` is not topologically slice;
  nothing is topologically slice in `ℝ⁴`, which has no boundary.
* Properties: a slice disc meets the boundary of the ambient space exactly in its boundary, which
  it determines; the boundary of a slice disc lies in the disc, is a circle that bounds a disc,
  and disc and boundary are compact; slice discs are proper submanifolds of dimension two and not
  three; invariance under homeomorphisms of the ambient space.
* Knots: the boundary of a slice disc is the image of a knot in the boundary of the ambient
  space, so a subset of the boundary `3`-manifold that is topologically slice is the image of a
  knot there.
* Local flatness: every point of a slice disc off its boundary has an open neighbourhood that,
  with its part in the disc, is homeomorphic to the pair `(ℝ⁴, ℝ² × 0)`; the bulged disc
  `x₂ = 0`, `x₃ = 1 - x₀² - x₁²`, a closed disc bounded by the great circle whose centre touches
  the unit sphere, is not a slice disc.
* Other `4`-manifolds: the circle `S¹ × {p}` of `S¹ × S²` bounds the slice disc `D² × {p}` in
  `D² × S²`; in `S¹ × D³` it is the image of a knot in the boundary that is not topologically
  slice, as is any subset on which a continuous map from the ambient space to the circle is
  injective.
* A knotted example: the half-spin of an arc of the polynomial trefoil is a slice disc in the
  closed half-space of `ℝ⁴`, bounded by the arc together with its mirror image (a square knot);
  slice discs are carried along open embeddings, so this knot is also topologically slice in the
  closed unit ball.
* Smooth slice discs: a smooth slice surface of genus zero of a knot in the unit sphere of `ℝ⁴`,
  in the sense of `Knot.IsSliceSurface`, is a slice disc in the closed unit ball with boundary the
  knot, so smoothly slice knots are topologically slice.
-/

namespace TopManifold

open Set Metric
open scoped Manifold

variable {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X']

/-! ### The flat disc and the standard unknot -/

/-- The flat disc `x₂ = x₃ = 0` in the closed unit ball of `ℝ⁴` is a slice disc of the great
circle that it cuts out of the unit sphere. -/
theorem flatDisc_isSliceDisc :
    IsSliceDisc {x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0}
      {x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0 ∧
          ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1} :=
  isSliceDisc_flatDisc

/-- The great circle `x₂ = x₃ = 0` of the unit sphere, a subset of the closed unit ball of `ℝ⁴`,
is topologically slice. -/
theorem greatCircle_isTopologicallySlice :
    IsTopologicallySlice {x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0 ∧
        ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1} :=
  isTopologicallySlice_greatCircle

/-- The great circle `x₂ = x₃ = 0` of the unit sphere of `ℝ⁴`, carried into the closed unit ball
by the inclusion of the sphere, is topologically slice. -/
theorem sphere_greatCircle_isTopologicallySlice :
    IsTopologicallySlice
      ({p | ∃ q ∈ {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0},
          (q : EuclideanSpace ℝ (Fin 4)) = p} :
        Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
  isTopologicallySlice_sphere_greatCircle

/-! ### Non-examples -/

/-- The empty set is not topologically slice. -/
theorem empty_not_isTopologicallySlice : ¬ IsTopologicallySlice (∅ : Set X) :=
  not_isTopologicallySlice_empty

/-- The flat disc is not a slice disc of the empty set. -/
theorem flatDisc_not_isSliceDisc_empty :
    ¬ IsSliceDisc {x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0} ∅ :=
  fun h => h.nonempty_boundary.ne_empty rfl

/-- No set is a slice disc of a point. -/
theorem not_isSliceDisc_singleton (D : Set X) (x : X) : ¬ IsSliceDisc D {x} :=
  IsSliceDisc.not_singleton D x

/-- The flat disc is not a slice disc of its centre. -/
theorem flatDisc_not_isSliceDisc_center :
    ¬ IsSliceDisc {x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0}
      {⟨0, mem_closedBall_self zero_le_one⟩} :=
  IsSliceDisc.not_singleton _ _

/-- The plane `x₂ = x₃ = 0` of `ℝ⁴` is a proper `2`-dimensional submanifold. -/
theorem plane_isProperSubmanifold :
    IsProperSubmanifold 4 2
      {x : EuclideanSpace ℝ (Fin 4) | ∀ i : Fin 4, 2 ≤ (i : ℕ) → x i = 0} :=
  isProperSubmanifold_coordPlane (by norm_num)

/-- The plane `x₂ = x₃ = 0` of `ℝ⁴` is not a slice disc of anything: it is not compact. -/
theorem plane_not_isSliceDisc (K : Set (EuclideanSpace ℝ (Fin 4))) :
    ¬ IsSliceDisc {x : EuclideanSpace ℝ (Fin 4) | ∀ i : Fin 4, 2 ≤ (i : ℕ) → x i = 0} K :=
  fun h => not_isCompact_coordPlane (by norm_num) h.isCompact

/-- The flat disc of radius `1/2` in the closed unit ball of `ℝ⁴` is not a slice disc of
anything: it is closed and homeomorphic to a disc, but it does not reach the unit sphere. -/
theorem halfDisc_not_isSliceDisc (K : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ¬ IsSliceDisc {x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0 ∧
        ‖(x : EuclideanSpace ℝ (Fin 4))‖ ≤ 1 / 2} K := by
  intro h
  obtain ⟨x, hx⟩ := h.nonempty_boundary
  rw [h.boundary_eq_inter_sphere] at hx
  have h1 : ‖(x : EuclideanSpace ℝ (Fin 4))‖ ≤ 1 / 2 := hx.1.2.2
  have h2 : ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 := hx.2
  linarith

/-- The circle of radius `1/2` in the plane `x₂ = x₃ = 0`, which lies in the interior of the
closed unit ball of `ℝ⁴`, is not topologically slice. -/
theorem interiorCircle_not_isTopologicallySlice :
    ¬ IsTopologicallySlice {x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0 ∧
        ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 / 2} := by
  intro h
  obtain ⟨x, hx⟩ : ∃ x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ((x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0 ∧
        ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 / 2) := by
    obtain ⟨D, hD⟩ := h
    exact hD.nonempty_boundary
  have h1 : ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 := by
    have := h.subset_boundary hx
    rwa [boundary_closedBall] at this
  have h2 := hx.2.2
  linarith

/-- A subset of the unit sphere is not a slice disc in the closed unit ball of `ℝ⁴`: a slice disc
meets the sphere only in its boundary circle. -/
theorem not_isSliceDisc_of_subset_sphere {D K : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hD : D ⊆ {x | ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1}) : ¬ IsSliceDisc D K := by
  intro h
  have hK : K = D := by
    rw [h.boundary_eq_inter_sphere]
    exact inter_eq_left.2 hD
  exact h.ssubset.ne hK

/-- No set is a slice disc of itself. -/
theorem self_not_isSliceDisc (D : Set X) : ¬ IsSliceDisc D D :=
  not_isSliceDisc_self D

/-- No subset of `ℝ⁴`, a manifold without boundary, is topologically slice in `ℝ⁴`. -/
theorem euclideanSpace_not_isTopologicallySlice (K : Set (EuclideanSpace ℝ (Fin 4))) :
    ¬ IsTopologicallySlice K :=
  not_isTopologicallySlice_euclideanSpace K

/-! ### Properties -/

/-- The boundary of a slice disc is the boundary of the disc as a surface. -/
theorem boundary_eq_image_boundary_of_isSliceDisc {D K : Set X} (h : IsSliceDisc D K) :
    K = Subtype.val '' boundary 2 D :=
  h.boundary_eq_image_boundary

/-- A slice disc meets the boundary of the ambient space exactly in its boundary. -/
theorem boundary_eq_inter_boundary_of_isSliceDisc {D K : Set X} (h : IsSliceDisc D K) :
    K = D ∩ boundary 4 X :=
  h.boundary_eq_inter_boundary

/-- A slice disc in the closed unit ball of `ℝ⁴` meets the unit sphere exactly in its
boundary. -/
theorem boundary_eq_inter_sphere_of_isSliceDisc
    {D K : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : IsSliceDisc D K) :
    K = D ∩ {x | ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1} :=
  h.boundary_eq_inter_sphere

/-- A slice disc in a `4`-manifold with boundary, modelled on the closed half-space, meets the
boundary of the manifold exactly in its boundary. -/
theorem boundary_eq_inter_modelBoundary_of_isSliceDisc [ChartedSpace (EuclideanHalfSpace 4) X]
    {D K : Set X} (h : IsSliceDisc D K) : K = D ∩ (𝓡∂ 4).boundary X := by
  rw [← boundary_eq_modelBoundary]
  exact h.boundary_eq_inter_boundary

/-- A topologically slice set lies in the boundary of the ambient space. -/
theorem subset_boundary_of_isTopologicallySlice {K : Set X} (h : IsTopologicallySlice K) :
    K ⊆ boundary 4 X :=
  h.subset_boundary

/-- A topologically slice subset of the closed unit ball of `ℝ⁴` lies on the unit sphere. -/
theorem subset_sphere_of_isTopologicallySlice
    {K : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : IsTopologicallySlice K) :
    K ⊆ {x | ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1} := by
  rw [← boundary_closedBall]
  exact h.subset_boundary

/-- The boundary of a slice disc is determined by the disc: it does not depend on the
homeomorphism with the closed unit disc. -/
theorem boundary_unique_of_isSliceDisc {D K K' : Set X} (h : IsSliceDisc D K)
    (h' : IsSliceDisc D K') : K = K' :=
  h.boundary_unique h'

/-- The boundary of a slice disc is a proper part of the disc. -/
theorem boundary_ssubset_of_isSliceDisc {D K : Set X} (h : IsSliceDisc D K) : K ⊂ D :=
  h.ssubset

/-- A slice disc is not a proper submanifold of dimension three. -/
theorem not_isProperSubmanifold_three_of_isSliceDisc {D K : Set X} (h : IsSliceDisc D K) :
    ¬ IsProperSubmanifold 4 3 D :=
  h.not_isProperSubmanifold_three

/-- The boundary of a slice disc bounds a disc: it is the image of the unit circle under an
embedding of the closed unit disc of `ℂ`. -/
theorem boundsDisk_of_isSliceDisc {D K : Set X} (h : IsSliceDisc D K) : Surface.BoundsDisk K :=
  h.boundsDisk

/-- A topologically slice set bounds a disc. -/
theorem boundsDisk_of_isTopologicallySlice {K : Set X} (h : IsTopologicallySlice K) :
    Surface.BoundsDisk K :=
  h.boundsDisk

/-- The boundary of a slice disc consists of the points of the disc at which it has a chart of
type (β). -/
theorem mem_boundary_iff_hasBoundaryChartAt_of_isSliceDisc {D K : Set X} (h : IsSliceDisc D K)
    {x : X} (hx : x ∈ D) : x ∈ K ↔ HasBoundaryChartAt 4 2 D x :=
  h.mem_boundary_iff_hasBoundaryChartAt hx

/-- The boundary of a slice disc lies in the disc. -/
theorem boundary_subset_of_isSliceDisc {D K : Set X} (h : IsSliceDisc D K) : K ⊆ D :=
  h.subset

/-- A slice disc is a proper `2`-dimensional submanifold. -/
theorem isProperSubmanifold_of_isSliceDisc {D K : Set X} (h : IsSliceDisc D K) :
    IsProperSubmanifold 4 2 D :=
  h.isProperSubmanifold

/-- A slice disc is closed. -/
theorem isClosed_of_isSliceDisc {D K : Set X} (h : IsSliceDisc D K) : IsClosed D :=
  h.isProperSubmanifold.2.1

/-- A slice disc is compact. -/
theorem isCompact_of_isSliceDisc {D K : Set X} (h : IsSliceDisc D K) : IsCompact D :=
  h.isCompact

/-- The boundary of a slice disc is compact. -/
theorem isCompact_boundary_of_isSliceDisc {D K : Set X} (h : IsSliceDisc D K) : IsCompact K :=
  h.isCompact_boundary

/-- The boundary of a slice disc is homeomorphic to the unit circle. -/
theorem nonempty_homeomorph_circle_of_isSliceDisc {D K : Set X} (h : IsSliceDisc D K) :
    Nonempty (K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  h.nonempty_homeomorph_circle

/-- A slice disc is homeomorphic to the closed unit disc. -/
theorem nonempty_homeomorph_disc_of_isSliceDisc {D K : Set X} (h : IsSliceDisc D K) :
    Nonempty (D ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  let ⟨_, e, _⟩ := h
  ⟨e.symm⟩

/-- A topologically slice set is compact, non-empty and homeomorphic to the unit circle. -/
theorem isCompact_of_isTopologicallySlice {K : Set X} (h : IsTopologicallySlice K) :
    IsCompact K ∧ K.Nonempty ∧ Nonempty (K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  let ⟨_, hD⟩ := h
  ⟨hD.isCompact_boundary, hD.nonempty_boundary, hD.nonempty_homeomorph_circle⟩

/-- A homeomorphism of ambient spaces carries slice discs to slice discs. -/
theorem isSliceDisc_image_of_homeomorph (h : X ≃ₜ X') {D K : Set X} (hD : IsSliceDisc D K) :
    IsSliceDisc (h '' D) (h '' K) :=
  hD.image_homeomorph h

/-- Being topologically slice is invariant under homeomorphisms of the ambient space. -/
theorem isTopologicallySlice_image_iff (h : X ≃ₜ X') (K : Set X) :
    IsTopologicallySlice (h '' K) ↔ IsTopologicallySlice K :=
  isTopologicallySlice_image_homeomorph h

/-! ### The flat disc has one boundary; a disc that is not proper -/

/-- The flat disc `x₂ = x₃ = 0` in the closed unit ball of `ℝ⁴` is a slice disc of the great
circle and of nothing else. -/
theorem flatDisc_isSliceDisc_iff (K : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    IsSliceDisc {x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0} K ↔
      K = {x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0 ∧
          ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1} :=
  isSliceDisc_flatDisc_iff K

/-- The closed flat disc `‖x‖ ≤ 1`, `x₂ = x₃ = 0` of `ℝ⁴` is homeomorphic to the closed unit disc
of the plane. -/
theorem closedDisc_nonempty_homeomorph_disc :
    Nonempty (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
      {x : EuclideanSpace ℝ (Fin 4) | ‖x‖ ≤ 1 ∧ x ∈ coordPlane 4 2}) :=
  ⟨closedDiscHomeomorph⟩

/-- The closed flat disc `‖x‖ ≤ 1`, `x₂ = x₃ = 0` of `ℝ⁴` is not a slice disc of anything: it is
a disc, but not a proper submanifold. -/
theorem closedDisc_not_isSliceDisc (K : Set (EuclideanSpace ℝ (Fin 4))) :
    ¬ IsSliceDisc {x : EuclideanSpace ℝ (Fin 4) | ‖x‖ ≤ 1 ∧ x ∈ coordPlane 4 2} K :=
  not_isSliceDisc_closedDisc K

/-! ### The boundary of a slice disc is a knot in the boundary of the ambient space -/

/-- The boundary of a slice disc in `X` is the image of a knot, in the topological category, in
the boundary of `X`. -/
theorem exists_isLocallyFlatKnot_boundary_of_isSliceDisc {D K : Set X} (h : IsSliceDisc D K) :
    ∃ f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → boundary 4 X,
      IsLocallyFlatKnot f ∧ range f = Subtype.val ⁻¹' K :=
  isKnotImage_iff_exists_isLocallyFlatKnot.1 h.isKnotImage_boundary

/-- In a `4`-manifold with boundary in Mathlib's sense, a subset of the boundary that is
topologically slice is the image of a knot in the boundary `3`-manifold. -/
theorem exists_isLocallyFlatKnot_of_isTopologicallySlice_modelBoundary
    [ChartedSpace (EuclideanHalfSpace 4) X] {K : Set ((𝓡∂ 4).boundary X)}
    (h : IsTopologicallySlice (Subtype.val '' K : Set X)) :
    ∃ f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → (𝓡∂ 4).boundary X,
      IsLocallyFlatKnot f ∧ range f = K :=
  isKnotImage_iff_exists_isLocallyFlatKnot.1 h.isKnotImage_modelBoundary

/-- A subset of the unit sphere of `ℝ⁴` that is topologically slice in the closed unit ball is
the image of a knot in the `3`-sphere. -/
theorem exists_isLocallyFlatKnot_of_isTopologicallySlice_sphere
    {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : IsTopologicallySlice ({p | ∃ q ∈ K, (q : EuclideanSpace ℝ (Fin 4)) = p} :
      Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1))) :
    ∃ f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsLocallyFlatKnot f ∧ range f = K :=
  isKnotImage_iff_exists_isLocallyFlatKnot.1 h.isKnotImage_sphere

/-! ### Local flatness at the points off the boundary -/

/-- Every point of a slice disc `D` off its boundary has an open neighbourhood `U` in the ambient
space with a homeomorphism of pairs `(U, U ∩ D) ≅ (ℝ⁴, ℝ² × 0)` that sends the point to the
origin: a slice disc is locally flat at its interior points, not only along its boundary. -/
theorem exists_flat_pair_of_isSliceDisc {D K : Set X} (h : IsSliceDisc D K) {x : X} (hx : x ∈ D)
    (hxK : x ∉ K) :
    ∃ (U : Set X) (hxU : x ∈ U), IsOpen U ∧ ∃ e : U ≃ₜ EuclideanSpace ℝ (Fin 4),
      e ⟨x, hxU⟩ = 0 ∧ ∀ y : U, (y : X) ∈ D ↔ ∀ i : Fin 4, 2 ≤ (i : ℕ) → e y i = 0 :=
  h.exists_homeomorph_euclideanSpace hx hxK

/-- The bulged disc `x₂ = 0`, `x₃ = 1 - x₀² - x₁²` in the closed unit ball of `ℝ⁴` is homeomorphic
to the closed unit disc, by a homeomorphism that carries the unit circle onto the great circle
`x₂ = x₃ = 0` of the unit sphere; but it is not a slice disc, of the great circle or of anything
else: its centre `(0, 0, 0, 1)`, an interior point of the disc, lies on the unit sphere. -/
theorem bulgedDisc_not_isSliceDisc :
    (∃ h : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
        {x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 =
            1 - (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 - (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2},
      (fun p => ((h p : _) : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) ''
          {p | ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} =
        {x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0 ∧
            ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1}) ∧
      ∀ K : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1),
        ¬ IsSliceDisc {x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 =
            1 - (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 - (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2} K :=
  ⟨⟨bulgedDiscHomeomorph, bulgedDiscHomeomorph_image_unitCircle⟩, not_isSliceDisc_bulgedDisc⟩

/-! ### The same boundary circle, slice in `D² × S²` and not slice in `S¹ × D³` -/

/-- In `D² × S²`, the product of the closed unit disc with the unit sphere of `ℝ³`, each disc
`D² × {p}` is a slice disc, bounded by the circle `S¹ × {p}`. -/
theorem meridianDisc_isSliceDisc {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) :
    IsSliceDisc
      {q : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        (q.2 : EuclideanSpace ℝ (Fin 3)) = p}
      {q | ‖(q.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 ∧ (q.2 : EuclideanSpace ℝ (Fin 3)) = p} :=
  isSliceDisc_closedBall_prod_singleton hp

/-- So the circle `S¹ × {p}` in the boundary `S¹ × S²` of `D² × S²` is topologically slice in
`D² × S²`. -/
theorem circle_isTopologicallySlice_of_disc_prod_sphere {p : EuclideanSpace ℝ (Fin 3)}
    (hp : ‖p‖ = 1) :
    IsTopologicallySlice
      {q : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        ‖(q.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 ∧ (q.2 : EuclideanSpace ℝ (Fin 3)) = p} :=
  ⟨_, isSliceDisc_closedBall_prod_singleton hp⟩

/-- A subset on which some continuous map from the ambient space to the circle is injective is
not topologically slice: over a slice disc the map would lift to the real line. -/
theorem not_isTopologicallySlice_of_injOn {K : Set X} {f : X → Circle} (hf : Continuous f)
    (hinj : InjOn f K) : ¬ IsTopologicallySlice K :=
  fun h => h.not_injOn_of_continuous hf hinj

/-- In `S¹ × D³`, the product of the circle with the closed unit ball of `ℝ³`, the circle
`S¹ × {b}` with `b` a unit vector is the image of a knot, in the topological category, in the
boundary, but it is not topologically slice: a knot in the boundary of a `4`-manifold need not be
slice in it. -/
theorem circle_not_isTopologicallySlice_of_circle_prod_ball {b : EuclideanSpace ℝ (Fin 3)}
    (hb : ‖b‖ = 1) :
    (∃ f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
        boundary 4 (Circle × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1),
      IsLocallyFlatKnot f ∧ range f =
        {z : boundary 4 (Circle × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) |
          ((z : Circle × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).2 :
            EuclideanSpace ℝ (Fin 3)) = b}) ∧
      ¬ IsTopologicallySlice
        {q : Circle × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
          (q.2 : EuclideanSpace ℝ (Fin 3)) = b} :=
  ⟨isKnotImage_iff_exists_isLocallyFlatKnot.1 (isKnotImage_boundary_circle_prod_singleton hb),
    not_isTopologicallySlice_circle_prod_singleton b⟩

/-! ### A slice disc of a knotted circle -/

/-- A slice disc whose boundary is knotted.  The arc `t ↦ (45 + 4t² - t⁴, t³ - 3t, t⁵ - 10t)`,
`-3 ≤ t ≤ 3`, is the part of the polynomial trefoil `(t³ - 3t, t⁴ - 4t², t⁵ - 10t)` that carries
its three crossings, placed in the half-space `ρ ≥ 0` of `ℝ³` with its two ends on the plane
`ρ = 0`.  Turning it about this plane through the closed half-space `q ≥ 0` of `ℝ⁴` (the point
`(ρ, u, z)` sweeps the points `(q, p, u, z)` with `q + |p| = ρ`) gives a slice disc.  Its boundary
is the arc together with its mirror image in the plane `p = 0`, a curve of the type of the square
knot, the connected sum of the trefoil and its mirror image. -/
theorem spunTrefoilArc_isSliceDisc :
    IsSliceDisc
      {y : EuclideanHalfSpace 4 | ∃ t ∈ Icc (-3 : ℝ) 3,
        y.1 0 + |y.1 1| = 45 + 4 * t ^ 2 - t ^ 4 ∧ y.1 2 = t ^ 3 - 3 * t ∧ y.1 3 = t ^ 5 - 10 * t}
      {y : EuclideanHalfSpace 4 | y.1 0 = 0 ∧ ∃ t ∈ Icc (-3 : ℝ) 3,
        |y.1 1| = 45 + 4 * t ^ 2 - t ^ 4 ∧ y.1 2 = t ^ 3 - 3 * t ∧ y.1 3 = t ^ 5 - 10 * t} :=
  ⟨isProperSubmanifold_spunTrefoilDisc, exists_homeomorph_spunTrefoilDisc⟩

/-- The trefoil arc together with its mirror image, a knotted circle in the boundary `ℝ³` of the
closed half-space of `ℝ⁴`, is topologically slice. -/
theorem doubledTrefoilArc_isTopologicallySlice :
    IsTopologicallySlice
      {y : EuclideanHalfSpace 4 | y.1 0 = 0 ∧ ∃ t ∈ Icc (-3 : ℝ) 3,
        |y.1 1| = 45 + 4 * t ^ 2 - t ^ 4 ∧ y.1 2 = t ^ 3 - 3 * t ∧ y.1 3 = t ^ 5 - 10 * t} :=
  ⟨_, spunTrefoilArc_isSliceDisc⟩

/-- Slice discs are carried along open embeddings into Hausdorff spaces. -/
theorem isSliceDisc_image_of_isOpenEmbedding [T2Space X'] {e : X → X'}
    (he : Topology.IsOpenEmbedding e) {D K : Set X} (h : IsSliceDisc D K) :
    IsSliceDisc (e '' D) (e '' K) := by
  have hc : IsCompact D := h.isCompact
  obtain ⟨hD, φ, hφ⟩ := h
  refine ⟨hD.image_of_isOpenEmbedding_of_isCompact he hc,
    φ.trans (he.isEmbedding.homeomorphImage D), ?_⟩
  rw [← hφ, image_image]
  rfl

/-- The trefoil arc together with its mirror image is carried by an open embedding of the closed
half-space in the closed unit ball of `ℝ⁴` to a topologically slice knot there. -/
theorem doubledTrefoilArc_isTopologicallySlice_closedBall :
    ∃ e : EuclideanHalfSpace 4 → closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Topology.IsOpenEmbedding e ∧ IsTopologicallySlice (e ''
        {y : EuclideanHalfSpace 4 | y.1 0 = 0 ∧ ∃ t ∈ Icc (-3 : ℝ) 3,
          |y.1 1| = 45 + 4 * t ^ 2 - t ^ 4 ∧ y.1 2 = t ^ 3 - 3 * t ∧ y.1 3 = t ^ 5 - 10 * t}) :=
  ⟨_, isOpenEmbedding_closedBallChart_symm 4,
    _, isSliceDisc_image_of_isOpenEmbedding (isOpenEmbedding_closedBallChart_symm 4)
      spunTrefoilArc_isSliceDisc⟩

/-! ### Smooth slice discs -/

/-- A smooth slice disc is a slice disc.  Let `S` be a smooth slice surface of genus zero of the
knot `K` in the unit sphere of `ℝ⁴`, in the sense of `Knot.IsSliceSurface`.  Then `S`, as a
subset of the closed unit ball, is a slice disc whose boundary is the set of points of `K`. -/
theorem isSliceDisc_of_isSliceSurface
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {S : Set (EuclideanSpace ℝ (Fin 4))} (h : Knot.IsSliceSurface K S 0) :
    IsSliceDisc
      {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 | (p : EuclideanSpace ℝ (Fin 4)) ∈ S}
      {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        ∃ q ∈ K.carrier, (q : EuclideanSpace ℝ (Fin 4)) = p} := by
  obtain ⟨e⟩ := h.2.2.nonempty_homeomorph_closedBall
  exact h.isSliceDisc e.symm

/-- Smoothly slice knots are topologically slice: a knot in the unit sphere of `ℝ⁴` that bounds a
smooth slice surface of genus zero in the closed unit ball is topologically slice there. -/
theorem isTopologicallySlice_of_isSliceSurface
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {S : Set (EuclideanSpace ℝ (Fin 4))} (h : Knot.IsSliceSurface K S 0) :
    IsTopologicallySlice
      ({p | ∃ q ∈ K.carrier, (q : EuclideanSpace ℝ (Fin 4)) = p} :
        Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
  ⟨_, isSliceDisc_of_isSliceSurface h⟩

end TopManifold
