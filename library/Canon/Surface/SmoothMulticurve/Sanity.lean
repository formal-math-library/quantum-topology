/-
Tests for the notions of `Canon.Surface.SmoothMulticurve`.
-/
import Canon.Surface.SmoothMulticurve
import Canon.Lemmas.SharedLemmasB.SurfaceIsotopy
import Canon.Lemmas.Checks.SurfaceCurves.Smoothing
import Canon.Lemmas.Surface.SmoothLoop
import Canon.Lemmas.Surface.SmoothMulticurveCrossing
import Canon.Lemmas.Surface.SmoothMulticurveTwoPunctures
import Canon.Lemmas.SurfaceDiagram.Astroid
import Canon.Lemmas.SurfaceDiagram.Lemniscate
import Canon.Lemmas.SurfaceDiagram.RoundCircle
import Canon.Lemmas.SurfaceDiagram.SmoothMulticurve

/-!
# Tests for smooth multicurves, smooth isotopy and the isotopy classes of smooth multicurves

The examples live on three surfaces with boundary: the closed half-plane
`EuclideanHalfSpace 2`, with the round circles `halfPlaneCircle a` of radius `1` about
`(2, a)`, the figure eight `halfPlaneFigureEight` and the astroid `halfPlaneAstroid`;
the half-plane without the point `(2, 0)`, in which the circle `puncturedCircle 0`, the circle of
radius `1 / 2` with the same centre and the ellipse `puncturedEllipse` go round the puncture, while
`puncturedCircle 3` does not; and the half-plane without the points `(2, 0)` and `(2, 3)`, in which
the circles `twicePuncturedCircle 0` and `twicePuncturedCircle 3` go round one puncture each.  The
proofs are in `Canon.Lemmas.Surface.SmoothMulticurve`, `Canon.Lemmas.Surface.SmoothCurveTopology`,
`Canon.Lemmas.Surface.SmoothMulticurveExamples`, `Canon.Lemmas.Surface.SmoothMulticurveCrossing`,
`Canon.Lemmas.Surface.SmoothMulticurveTwoPunctures`, `Canon.Lemmas.SurfaceDiagram.Astroid`,
`Canon.Lemmas.SurfaceDiagram.Lemniscate` and `Canon.Lemmas.SurfaceDiagram.SmoothMulticurve`.
-/

namespace Surface.SmoothMulticurveSanity

open scoped Manifold ContDiff Topology

open Skein.SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The round circle of radius `1` about the point `(2, a)` of the closed half-plane. -/
abbrev halfPlaneCircle (a : ℝ) : Set (EuclideanHalfSpace 2) :=
  {x | (x.1 0 - 2) ^ 2 + (x.1 1 - a) ^ 2 = 1}

/-- The figure eight `(2 + cos t, sin t cos t)` of the closed half-plane, which crosses itself
at the point `(2, 0)`. -/
abbrev halfPlaneFigureEight : Set (EuclideanHalfSpace 2) :=
  {x | ∃ t : ℝ, x.1 0 = 2 + Real.cos t ∧ x.1 1 = Real.sin t * Real.cos t}

/-- The astroid `(2 + cos³ t, sin³ t)` of the closed half-plane, a closed curve with four cusps,
at the points `(3, 0)`, `(2, 1)`, `(1, 0)` and `(2, -1)`. -/
abbrev halfPlaneAstroid : Set (EuclideanHalfSpace 2) :=
  {x | ∃ t : ℝ, x.1 0 = 2 + Real.cos t ^ 3 ∧ x.1 1 = Real.sin t ^ 3}

/-- The round circle of radius `1` about `(2, a)` in the half-plane without the point `(2, 0)`:
for `a = 0` it goes round the puncture, for `a = 3` it does not. -/
abbrev puncturedCircle (a : ℝ) : Set PuncturedPlane.surface :=
  {x | (x.1.1 0 - 2) ^ 2 + (x.1.1 1 - a) ^ 2 = 1}

/-- The ellipse with half-axes `1` and `2` about the puncture `(2, 0)` of the half-plane; it meets
the circle of radius `1` about the puncture at the points `(1, 0)` and `(3, 0)`. -/
abbrev puncturedEllipse : Set PuncturedPlane.surface :=
  {x | 4 * (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = 4}

/-- The round circle of radius `1` about `(2, a)` in the half-plane without the points `(2, 0)`
and `(2, 3)`: for `a = 0` and for `a = 3` it goes round one of the two punctures. -/
abbrev twicePuncturedCircle (a : ℝ) : Set TwoPunctures.surface :=
  {x | (x.1.1 0 - 2) ^ 2 + (x.1.1 1 - a) ^ 2 = 1}

/-! ## Smooth simple closed curves -/

/-- The smooth simple closed curves are the loops of `Surface.IsSmoothLoop`, the smoothly embedded
circles, that lie in the interior. -/
theorem isSmoothSimpleClosedCurve_iff {C : Set F} : IsSmoothSimpleClosedCurve C ↔
    IsSmoothLoop (𝓡∂ 2) C ∧ ∀ x ∈ C, (𝓡∂ 2).IsInteriorPoint x :=
  isSmoothSimpleClosedCurve_iff_isSmoothLoop

/-- A smooth simple closed curve is a simple closed curve: the image of an embedding of the
circle. -/
theorem isSimpleClosedCurve_of_isSmoothSimpleClosedCurve {C : Set F}
    (h : IsSmoothSimpleClosedCurve C) : IsSimpleClosedCurve C :=
  h.isSimpleClosedCurve

/-- A smooth simple closed curve is compact. -/
theorem isCompact_of_isSmoothSimpleClosedCurve {C : Set F} (h : IsSmoothSimpleClosedCurve C) :
    IsCompact C :=
  h.isCompact

/-- A smooth simple closed curve is connected. -/
theorem isConnected_of_isSmoothSimpleClosedCurve {C : Set F} (h : IsSmoothSimpleClosedCurve C) :
    IsConnected C :=
  h.isConnected

/-- A smooth simple closed curve lies in the interior of the surface. -/
theorem isInteriorPoint_of_isSmoothSimpleClosedCurve {C : Set F}
    (h : IsSmoothSimpleClosedCurve C) {p : F} (hp : p ∈ C) : (𝓡∂ 2).IsInteriorPoint p :=
  h.isInteriorPoint hp

/-- A smooth simple closed curve is a smooth arc near each of its points: in smooth plane
coordinates centred at the point it is the first coordinate axis. -/
theorem isArcAt_of_isSmoothSimpleClosedCurve {C : Set F} (h : IsSmoothSimpleClosedCurve C)
    {p : F} (hp : p ∈ C) : IsArcAt C p :=
  h.isArcAt hp

/-- The empty set is not a smooth simple closed curve. -/
theorem not_isSmoothSimpleClosedCurve_empty : ¬ IsSmoothSimpleClosedCurve (∅ : Set F) :=
  Surface.not_isSmoothSimpleClosedCurve_empty

/-- A point is not a smooth simple closed curve. -/
theorem not_isSmoothSimpleClosedCurve_singleton (x : F) :
    ¬ IsSmoothSimpleClosedCurve ({x} : Set F) :=
  Surface.not_isSmoothSimpleClosedCurve_singleton x

/-- A diffeomorphism of the surface carries the smooth simple closed curves to the smooth simple
closed curves. -/
theorem isSmoothSimpleClosedCurve_image_iff (φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F) (C : Set F) :
    IsSmoothSimpleClosedCurve (φ '' C) ↔ IsSmoothSimpleClosedCurve C :=
  Surface.isSmoothSimpleClosedCurve_image_iff φ C

/-- In the punctured half-plane the round circle about the puncture is a smooth simple closed
curve. -/
theorem isSmoothSimpleClosedCurve_core :
    IsSmoothSimpleClosedCurve (puncturedCircle 0) :=
  Surface.isSmoothSimpleClosedCurve_core

/-- In the punctured half-plane the round circle of radius `1 / 2` about the puncture is a
smooth simple closed curve. -/
theorem isSmoothSimpleClosedCurve_halfCircle :
    IsSmoothSimpleClosedCurve
      {x : PuncturedPlane.surface | (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = 1 / 4} :=
  Surface.isSmoothSimpleClosedCurve_halfCircle

section HalfPlane

attribute [local instance] PuncturedPlane.t2Space_halfSpace

/-- Each round circle `halfPlaneCircle a` of the half-plane is a smooth simple closed curve. -/
theorem isSmoothSimpleClosedCurve_circle (a : ℝ) :
    IsSmoothSimpleClosedCurve (halfPlaneCircle a) :=
  Surface.isSmoothSimpleClosedCurve_circle a

/-- The round circle of radius `1` about `(1, 0)`, which touches the boundary of the half-plane
at the origin, is not a smooth simple closed curve: it does not lie in the interior. -/
theorem not_isSmoothSimpleClosedCurve_tangent_circle :
    ¬ IsSmoothSimpleClosedCurve
      {x : EuclideanHalfSpace 2 | (x.1 0 - 1) ^ 2 + x.1 1 ^ 2 = 1} :=
  Surface.not_isSmoothSimpleClosedCurve_tangent_circle

/-- Two disjoint round circles of the half-plane are not one smooth simple closed curve. -/
theorem not_isSmoothSimpleClosedCurve_two_circles :
    ¬ IsSmoothSimpleClosedCurve (halfPlaneCircle 0 ∪ halfPlaneCircle 3) :=
  Surface.not_isSmoothSimpleClosedCurve_two_circles

/-- The figure eight of the half-plane is not a smooth simple closed curve, although it is the
image of a smooth closed curve of period `1` with nowhere vanishing velocity in the interior of
the half-plane: that curve passes twice through the crossing point, and the figure eight is not
an embedded circle. -/
theorem not_isSmoothSimpleClosedCurve_figureEight :
    ¬ IsSmoothSimpleClosedCurve halfPlaneFigureEight := fun h =>
  not_isSimpleClosedCurve_lemniscate (lemniscate_eq ▸ h.isSimpleClosedCurve)

/-- The astroid of the half-plane is not a smooth simple closed curve, although it is the image
of a smooth closed curve of period `1` in the interior of the half-plane which is injective
modulo the integers: the velocity of that curve vanishes at the four cusps, and near the cusp
`(3, 0)` the astroid is not a smooth arc. -/
theorem not_isSmoothSimpleClosedCurve_astroid :
    ¬ IsSmoothSimpleClosedCurve halfPlaneAstroid := fun h =>
  not_isArcAt_astroid
    ((astroid_eq ▸ h : IsSmoothSimpleClosedCurve astroid).isArcAt (Set.mem_range_self 0))

end HalfPlane

/-! ## Curves that bound a smooth disc -/

/-- A curve that bounds a smooth disc bounds a disc: it is the image of the unit circle under an
embedding of the closed unit disc. -/
theorem boundsDisk_of_boundsSmoothDisk {C : Set F} (h : BoundsSmoothDisk C) : BoundsDisk C :=
  h.boundsDisk

/-- A curve that bounds a smooth disc is a contractible simple closed curve. -/
theorem isContractibleCurve_of_boundsSmoothDisk {C : Set F} (h : BoundsSmoothDisk C) :
    IsContractibleCurve C :=
  h.isContractibleCurve

/-- A curve that bounds a smooth disc is a smooth simple closed curve. -/
theorem isSmoothSimpleClosedCurve_of_boundsSmoothDisk {C : Set F} (h : BoundsSmoothDisk C) :
    IsSmoothSimpleClosedCurve C :=
  h.isSmoothSimpleClosedCurve

/-- The empty set does not bound a smooth disc. -/
theorem not_boundsSmoothDisk_empty : ¬ BoundsSmoothDisk (∅ : Set F) :=
  Surface.not_boundsSmoothDisk_empty

/-- A diffeomorphism of the surface carries the curves that bound a smooth disc to the curves
that bound a smooth disc. -/
theorem boundsSmoothDisk_image_iff (φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F) (C : Set F) :
    BoundsSmoothDisk (φ '' C) ↔ BoundsSmoothDisk C :=
  Surface.boundsSmoothDisk_image_iff φ C

/-- In the punctured half-plane the round circle about the puncture does not bound a smooth
disc. -/
theorem not_boundsSmoothDisk_core :
    ¬ BoundsSmoothDisk (puncturedCircle 0) :=
  Surface.not_boundsSmoothDisk_core

/-- In the punctured half-plane the round circle of radius `1 / 2` about the puncture does not
bound a smooth disc. -/
theorem not_boundsSmoothDisk_halfCircle :
    ¬ BoundsSmoothDisk
      {x : PuncturedPlane.surface | (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = 1 / 4} :=
  Surface.not_boundsSmoothDisk_halfCircle

/-- In the punctured half-plane a round circle that does not go round the puncture bounds a
smooth disc. -/
theorem boundsSmoothDisk_preimage_circle_three :
    BoundsSmoothDisk (puncturedCircle 3) :=
  Surface.boundsSmoothDisk_preimage_circle_three

section HalfPlane

attribute [local instance] PuncturedPlane.t2Space_halfSpace

/-- Each round circle `halfPlaneCircle a` of the half-plane bounds a smooth disc. -/
theorem boundsSmoothDisk_circle (a : ℝ) : BoundsSmoothDisk (halfPlaneCircle a) :=
  Surface.boundsSmoothDisk_circle a

end HalfPlane

/-! ## Smooth multicurves -/

/-- The empty set is a smooth multicurve. -/
theorem isSmoothMulticurve_empty : IsSmoothMulticurve (∅ : Set F) :=
  Surface.isSmoothMulticurve_empty

/-- A single smooth simple closed curve that does not bound a smooth disc is a smooth
multicurve. -/
theorem isSmoothMulticurve_of_isSmoothSimpleClosedCurve {C : Set F}
    (h : IsSmoothSimpleClosedCurve C) (h' : ¬ BoundsSmoothDisk C) : IsSmoothMulticurve C :=
  h.isSmoothMulticurve h'

/-- A curve that bounds a smooth disc is not a smooth multicurve. -/
theorem not_isSmoothMulticurve_of_boundsSmoothDisk {C : Set F} (h : BoundsSmoothDisk C) :
    ¬ IsSmoothMulticurve C :=
  h.not_isSmoothMulticurve

/-- A smooth multicurve is compact. -/
theorem isCompact_of_isSmoothMulticurve {C : Set F} (h : IsSmoothMulticurve C) : IsCompact C :=
  h.isCompact

/-- Each connected component of a smooth multicurve is a smooth simple closed curve that does not
bound a smooth disc. -/
theorem isSmoothSimpleClosedCurve_connectedComponentIn {C : Set F} (h : IsSmoothMulticurve C)
    {p : F} (hp : p ∈ C) : IsSmoothSimpleClosedCurve (connectedComponentIn C p) ∧
      ¬ BoundsSmoothDisk (connectedComponentIn C p) :=
  h.connectedComponentIn hp

/-- A connected smooth multicurve is a single smooth simple closed curve that does not bound a
smooth disc. -/
theorem isSmoothSimpleClosedCurve_of_isSmoothMulticurve_of_isConnected {C : Set F}
    (h : IsSmoothMulticurve C) (hconn : IsConnected C) :
    IsSmoothSimpleClosedCurve C ∧ ¬ BoundsSmoothDisk C :=
  h.of_isConnected hconn

/-- The union of two disjoint smooth multicurves is a smooth multicurve. -/
theorem isSmoothMulticurve_union {C D : Set F} (hC : IsSmoothMulticurve C)
    (hD : IsSmoothMulticurve D) (h : Disjoint C D) : IsSmoothMulticurve (C ∪ D) :=
  hC.union hD h

/-- A smooth multicurve is the union of finitely many pairwise disjoint simple closed curves. -/
theorem exists_isSimpleClosedCurve_of_isSmoothMulticurve {C : Set F} (h : IsSmoothMulticurve C) :
    ∃ (n : ℕ) (c : Fin n → Set F), (∀ i, IsSimpleClosedCurve (c i)) ∧
      Pairwise (Function.onFun Disjoint c) ∧ C = ⋃ i, c i :=
  h.exists_isSimpleClosedCurve

/-- A multicurve all of whose connected components are smooth simple closed curves is a smooth
multicurve. -/
theorem isSmoothMulticurve_of_isMulticurve {C : Set F} (h : IsMulticurve C)
    (hs : ∀ p ∈ C, IsSmoothSimpleClosedCurve (connectedComponentIn C p)) :
    IsSmoothMulticurve C :=
  h.isSmoothMulticurve hs

/-- A diffeomorphism of the surface carries the smooth multicurves to the smooth multicurves. -/
theorem isSmoothMulticurve_image_iff (φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F) (C : Set F) :
    IsSmoothMulticurve (φ '' C) ↔ IsSmoothMulticurve C :=
  Surface.isSmoothMulticurve_image_iff φ C

/-- In the punctured half-plane the round circle about the puncture is a smooth multicurve. -/
theorem isSmoothMulticurve_core :
    IsSmoothMulticurve (puncturedCircle 0) :=
  Surface.isSmoothMulticurve_core

/-- In the twice-punctured half-plane the circles about the two punctures together are a smooth
multicurve, with two curves. -/
theorem isSmoothMulticurve_cores :
    IsSmoothMulticurve
      (twicePuncturedCircle 0 ∪ twicePuncturedCircle 3) :=
  TwoPunctures.isSmoothMulticurve_cores

/-- In the punctured half-plane the round circles of radii `1` and `1 / 2` about the puncture
together are a smooth multicurve: its two curves are parallel. -/
theorem isSmoothMulticurve_core_union_halfCircle :
    IsSmoothMulticurve (puncturedCircle 0 ∪
      {x : PuncturedPlane.surface | (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = 1 / 4}) :=
  Surface.isSmoothMulticurve_core_union_halfCircle

/-- The curves of a smooth multicurve are disjoint.  In the punctured half-plane the round circle
and an ellipse about the puncture are smooth simple closed curves that bound no smooth disc, but
they cross, and together they are not a smooth multicurve. -/
theorem not_isSmoothMulticurve_core_union_ellipse :
    (IsSmoothSimpleClosedCurve (puncturedCircle 0) ∧ ¬ BoundsSmoothDisk (puncturedCircle 0)) ∧
      (IsSmoothSimpleClosedCurve puncturedEllipse ∧ ¬ BoundsSmoothDisk puncturedEllipse) ∧
      ¬ IsSmoothMulticurve (puncturedCircle 0 ∪ puncturedEllipse) :=
  ⟨⟨Surface.isSmoothSimpleClosedCurve_core, Surface.not_boundsSmoothDisk_core⟩,
    ⟨isSmoothSimpleClosedCurve_ellipse, not_boundsSmoothDisk_ellipse⟩,
    Surface.not_isSmoothMulticurve_core_union_ellipse⟩

/-- Every smooth multicurve is the underlying subset of a link diagram without crossings. -/
theorem exists_surfaceDiagram_carrier_eq {C : Set F} (hC : IsSmoothMulticurve C) :
    ∃ D : Skein.SurfaceDiagram (∅ : Set F), D.carrier = C ∧ D.crossings = ∅ :=
  Skein.SurfaceDiagram.exists_carrier_eq_of_isSmoothMulticurve hC

section HalfPlane

attribute [local instance] PuncturedPlane.t2Space_halfSpace

/-- A round circle of the half-plane is not a smooth multicurve: it bounds a smooth disc. -/
theorem not_isSmoothMulticurve_circle (a : ℝ) : ¬ IsSmoothMulticurve (halfPlaneCircle a) :=
  Surface.not_isSmoothMulticurve_circle a

end HalfPlane

/-! ## Smooth isotopy -/

/-- Every subset is smoothly isotopic to itself. -/
theorem smoothIsotopic_refl (C : Set F) : SmoothIsotopic C C :=
  SmoothIsotopic.refl C

/-- Smooth isotopy is symmetric. -/
theorem smoothIsotopic_symm {C D : Set F} (h : SmoothIsotopic C D) : SmoothIsotopic D C :=
  h.symm

/-- Smooth isotopy is transitive. -/
theorem smoothIsotopic_trans {C D E : Set F} (h : SmoothIsotopic C D)
    (h' : SmoothIsotopic D E) : SmoothIsotopic C E :=
  h.trans h'

/-- Smoothly isotopic subsets are isotopic: the isotopy of the surface restricts to an isotopy
through embeddings. -/
theorem isotopic_of_smoothIsotopic {C D : Set F} (h : SmoothIsotopic C D) : IsotopicB C D :=
  h.isotopic

/-- Smoothly isotopic subsets are ambient isotopic in the topological sense. -/
theorem ambientIsotopic_of_smoothIsotopic {C D : Set F} (h : SmoothIsotopic C D) :
    Knot.AmbientIsotopic C D :=
  SharedLemmasB.ambientIsotopic_of_smoothIsotopic h

/-- Smoothly isotopic subsets differ by a diffeomorphism of the surface. -/
theorem exists_diffeomorph_of_smoothIsotopic {C D : Set F} (h : SmoothIsotopic C D) :
    ∃ φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F, φ '' C = D :=
  h.exists_diffeomorph

/-- Only the empty set is smoothly isotopic to the empty set. -/
theorem smoothIsotopic_empty_left_iff {D : Set F} : SmoothIsotopic ∅ D ↔ D = ∅ :=
  Surface.smoothIsotopic_empty_left_iff

/-- The empty set is smoothly isotopic to the empty set only. -/
theorem smoothIsotopic_empty_right_iff {C : Set F} : SmoothIsotopic C ∅ ↔ C = ∅ :=
  Surface.smoothIsotopic_empty_right_iff

/-- A subset smoothly isotopic to a curve that bounds a smooth disc bounds a smooth disc. -/
theorem boundsSmoothDisk_of_smoothIsotopic {C D : Set F} (h : SmoothIsotopic C D)
    (hC : BoundsSmoothDisk C) : BoundsSmoothDisk D :=
  h.boundsSmoothDisk hC

/-- A subset smoothly isotopic to a smooth multicurve is a smooth multicurve. -/
theorem isSmoothMulticurve_of_smoothIsotopic {C D : Set F} (h : SmoothIsotopic C D)
    (hC : IsSmoothMulticurve C) : IsSmoothMulticurve D :=
  h.isSmoothMulticurve hC

/-- Link diagrams without crossings are isotopic, as diagrams, exactly if their underlying
subsets are smoothly isotopic. -/
theorem isotopic_iff_smoothIsotopic {D D' : Skein.SurfaceDiagram (∅ : Set F)}
    (h : D.crossings = ∅) (h' : D'.crossings = ∅) :
    D.IsotopicB D' ↔ SmoothIsotopic D.carrier D'.carrier :=
  Surface.isotopic_iff_smoothIsotopic h h'

/-- In the punctured half-plane the round circle about the puncture is not smoothly isotopic to
a round circle that does not go round the puncture. -/
theorem not_smoothIsotopic_core_circle_three :
    ¬ SmoothIsotopic (puncturedCircle 0) (puncturedCircle 3) :=
  Surface.not_smoothIsotopic_core_circle_three

/-- Smooth isotopy is finer than the action of the diffeomorphisms of the surface: in the
twice-punctured half-plane a diffeomorphism of the surface carries the circle about the first
puncture onto the circle about the second. -/
theorem exists_diffeomorph_image_core_zero :
    ∃ φ : TwoPunctures.surface ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ TwoPunctures.surface,
      φ '' twicePuncturedCircle 0 = twicePuncturedCircle 3 :=
  TwoPunctures.exists_diffeomorph_image_core_zero

/-- In the twice-punctured half-plane the circles about the two punctures are not smoothly
isotopic, although a diffeomorphism of the surface carries one onto the other. -/
theorem not_smoothIsotopic_cores :
    ¬ SmoothIsotopic (twicePuncturedCircle 0) (twicePuncturedCircle 3) :=
  TwoPunctures.not_smoothIsotopic_cores

section HalfPlane

attribute [local instance] PuncturedPlane.t2Space_halfSpace

/-- The topological relation is coarser: in the half-plane it bends a line, which no smooth isotopy
does. -/
theorem ambientIsotopic_and_not_smoothIsotopic :
    Knot.AmbientIsotopic {x : EuclideanHalfSpace 2 | x.1 1 = 0} {x | x.1 1 = |x.1 0 - 1|} ∧
      ¬ SmoothIsotopic {x : EuclideanHalfSpace 2 | x.1 1 = 0} {x | x.1 1 = |x.1 0 - 1|} :=
  ⟨SharedLemmasB.ambientIsotopic_bend, SharedLemmasB.not_smoothIsotopic_bend⟩

/-- Any two of the round circles `halfPlaneCircle a` of the half-plane are smoothly isotopic:
the translations along the boundary slide one onto the other. -/
theorem smoothIsotopic_circle (a a' : ℝ) :
    SmoothIsotopic (halfPlaneCircle a) (halfPlaneCircle a') :=
  Surface.smoothIsotopic_circle a a'

/-- An isotopy of the surface may move its boundary: a ray of the half-plane orthogonal to the
boundary is smoothly isotopic to a parallel one. -/
theorem smoothIsotopic_line :
    SmoothIsotopic {x : EuclideanHalfSpace 2 | x.1 1 = 0} {x | x.1 1 = 1} := by
  have hv : (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) 0 = 0 := by simp
  refine ⟨slide _ hv, fun x => rfl, fun p => ?_, ?_⟩
  · rw [slide_apply]
    exact Prod.ext rfl (Subtype.ext (by simp [slideMap]))
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [slide_apply, slideMap] using hx
    · intro hy
      refine ⟨⟨y.1 - !₂[0, 1], by simpa using y.2⟩, ?_, ?_⟩
      · simpa [sub_eq_zero] using hy
      · simp only [slide_apply, slideMap]
        exact Subtype.ext (by simp)

end HalfPlane

/-! ## Isotopy classes of smooth multicurves -/

/-- Two smooth multicurves have the same class exactly if they are smoothly isotopic. -/
theorem mk_eq_mk_iff {C D : Set F} (hC : IsSmoothMulticurve C) (hD : IsSmoothMulticurve D) :
    SmoothMulticurveClass.mk C hC = SmoothMulticurveClass.mk D hD ↔ SmoothIsotopic C D :=
  SmoothMulticurveClass.mk_eq_mk_iff hC hD

/-- On an oriented surface they are the isotopy classes of topological multicurves,
`Surface.MulticurveClass`. -/
theorem exists_equiv_multicurveClass (o : Manifold.Orientation (𝓡∂ 2) F) :
    ∃ e : SmoothMulticurveClass F ≃ MulticurveClass F, ∀ (C : Set F) (h : IsSmoothMulticurve C),
      e (.mk C h) = .mk C (h.isMulticurve o) :=
  Checks.exists_equiv_multicurveClass o

/-- Every class is the class of a smooth multicurve. -/
theorem exists_mk_eq (c : SmoothMulticurveClass F) :
    ∃ (C : Set F) (h : IsSmoothMulticurve C), SmoothMulticurveClass.mk C h = c :=
  c.exists_mk_eq

/-- The members of the class of a smooth multicurve `D` are the smooth multicurves that are
smoothly isotopic to `D`. -/
theorem mem_mk_iff {C D : Set F} (hD : IsSmoothMulticurve D) :
    C ∈ SmoothMulticurveClass.mk D hD ↔ IsSmoothMulticurve C ∧ SmoothIsotopic C D :=
  SmoothMulticurveClass.mem_mk_iff hD

/-- Every class has a member. -/
theorem exists_mem (c : SmoothMulticurveClass F) : ∃ C : Set F, C ∈ c :=
  c.exists_mem

/-- A subset is a member of at most one class. -/
theorem eq_of_mem {c c' : SmoothMulticurveClass F} {C : Set F} (h : C ∈ c) (h' : C ∈ c') :
    c = c' :=
  SmoothMulticurveClass.eq_of_mem h h'

/-- Two members of a class are smoothly isotopic. -/
theorem smoothIsotopic_of_mem {c : SmoothMulticurveClass F} {C D : Set F} (h : C ∈ c)
    (h' : D ∈ c) : SmoothIsotopic C D :=
  SmoothMulticurveClass.smoothIsotopic_of_mem h h'

/-- The empty multicurve is alone in its class. -/
theorem mk_empty_eq_mk_iff {C : Set F} (h : IsSmoothMulticurve (∅ : Set F))
    (hC : IsSmoothMulticurve C) :
    SmoothMulticurveClass.mk ∅ h = SmoothMulticurveClass.mk C hC ↔ C = ∅ :=
  SmoothMulticurveClass.mk_empty_eq_mk_iff h hC

/-- In the punctured half-plane the class of the round circle about the puncture is not the
class of the empty multicurve. -/
theorem mk_empty_ne_mk_core (h : IsSmoothMulticurve (∅ : Set PuncturedPlane.surface))
    (h' : IsSmoothMulticurve (puncturedCircle 0)) :
    SmoothMulticurveClass.mk ∅ h ≠ SmoothMulticurveClass.mk _ h' :=
  Surface.mk_empty_ne_mk_core h h'

/-- In the twice-punctured half-plane the class of the two circles about the punctures is not
the class of one of them. -/
theorem mk_core_zero_ne_mk_cores
    (h : IsSmoothMulticurve (twicePuncturedCircle 0))
    (h' : IsSmoothMulticurve
      (twicePuncturedCircle 0 ∪ twicePuncturedCircle 3)) :
    SmoothMulticurveClass.mk _ h ≠ SmoothMulticurveClass.mk _ h' :=
  TwoPunctures.mk_core_zero_ne_mk_cores h h'

/-- In the twice-punctured half-plane the circles about the two punctures have different
classes. -/
theorem mk_core_zero_ne_mk_core_three
    (h : IsSmoothMulticurve (twicePuncturedCircle 0))
    (h' : IsSmoothMulticurve (twicePuncturedCircle 3)) :
    SmoothMulticurveClass.mk _ h ≠ SmoothMulticurveClass.mk _ h' :=
  TwoPunctures.mk_core_zero_ne_mk_core_three h h'

/-- In the punctured half-plane the class of the two concentric circles about the puncture is
not the class of one of them. -/
theorem mk_core_ne_mk_core_union_halfCircle
    (h : IsSmoothMulticurve (puncturedCircle 0))
    (h' : IsSmoothMulticurve (puncturedCircle 0 ∪
      {x : PuncturedPlane.surface | (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = 1 / 4})) :
    SmoothMulticurveClass.mk _ h ≠ SmoothMulticurveClass.mk _ h' :=
  Surface.mk_core_ne_mk_core_union_halfCircle h h'

end Surface.SmoothMulticurveSanity
