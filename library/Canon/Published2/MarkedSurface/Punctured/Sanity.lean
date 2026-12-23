/-
Tests for the punctured surface of a marked surface and for unpunctured marked surfaces.
-/
import Canon.Geometry.Manifold.PuncturedBoundary
import Canon.Published2.MarkedSurface.Iso
import Canon.Published2.MarkedSurface.Punctured
import Canon.Published2.ManifoldOrientation.Induced.Sanity
import Canon.Skein.GeneralizedMarkedSurface
import Canon.Skein.Surface.Triangulation.Ideal.Bordered
import Canon.Surface.PuncturedBordered.Sanity
import Canon.Topology.Surface.MarkedSurface.Puncture.Sanity
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for `Published2.MarkedSurface.punctured` and `Published2.MarkedSurface.IsUnpunctured`

* A compact oriented surface without a non-empty finite set of marked points is a punctured bordered
  surface exactly when every component of its boundary has a marked point
  (`isPuncturedBordered_iff`); for the closed disc, when some marked point lies on the boundary
  circle (`isPuncturedBordered_closedBall_iff`).
* Examples: the sphere without a point is the plane (`nonempty_homeomorph_sphere`), and without
  marked points nothing is removed (`punctured_empty`).
* The boundary of the punctured surface is the punctured boundary (`image_boundary_punctured`), and
  isomorphisms of marked surfaces restrict to the punctured surfaces (`image_punctured`).
* Link with the punctured surfaces of the library: `coe_punctured_eq_carrier`.
* Unpunctured means without punctures (`isUnpunctured_iff_forall_not_isPuncture`); for compact
  connected oriented surfaces it is the notion of the library
  (`isMarkedSurface_iff_isUnpunctured`).  The half-plane marked at the origin is unpunctured
  (`isUnpunctured_halfPlane`), the plane with a marked point is not (`not_isUnpunctured_plane`).
-/

namespace Published2.MarkedSurface.PuncturedSanity

open scoped Manifold ContDiff
open Set

section Topology

variable {S : Type*} [TopologicalSpace S] [T1Space S]

/-- Without marked points nothing is removed. -/
theorem punctured_empty : punctured (∅ : Finset S) = ⊤ := by
  ext p
  simp [punctured]

/-- The more points are marked, the smaller is the punctured surface; it determines the marked
points. -/
theorem punctured_le_punctured_iff (M M' : Finset S) : punctured M ≤ punctured M' ↔ M' ⊆ M := by
  rw [← SetLike.coe_subset_coe, ← Finset.coe_subset]
  exact compl_subset_compl

/-- Link: for the punctured surfaces of the library, the surface without its punctures. -/
theorem coe_punctured_eq_carrier {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [T1Space F]
    [ChartedSpace H F] (P : PuncturedSurface 𝓝 F) : (punctured P.punctures : Set F) = P.carrier :=
  rfl

end Topology

/-- Without one point the sphere is homeomorphic to the plane. -/
theorem nonempty_homeomorph_sphere
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Nonempty (punctured {p} ≃ₜ EuclideanSpace ℝ (Fin 2)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h1 : (punctured {p} : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) =
      (stereographic' 2 p).source := by
    rw [stereographic'_source]
    exact congrArg compl (Finset.coe_singleton p)
  exact ⟨(Homeomorph.setCongr h1).trans ((stereographic' 2 p).toHomeomorphSourceTarget.trans
    ((Homeomorph.setCongr (stereographic'_target p)).trans (Homeomorph.Set.univ _)))⟩

section Surface

universe u v

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type v} [TopologicalSpace S] [T1Space S] [ChartedSpace H S]

/-- The boundary of the punctured surface is the punctured boundary: the boundary of the surface
without the marked points. -/
theorem image_boundary_punctured (M : Finset S) :
    ((↑) : punctured M → S) '' I.boundary (punctured M) = I.puncturedBoundary S M := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, y.2⟩
  · exact fun hx => ⟨⟨x, hx.2⟩, hx.1, rfl⟩

/-- An isomorphism of marked surfaces restricts to the punctured surfaces. -/
theorem image_punctured [IsManifold I ∞ S] {E' H' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {S' : Type*}
    [TopologicalSpace S'] [T1Space S'] [ChartedSpace H' S'] [IsManifold I' ∞ S'] {M : Finset S}
    {M' : Finset S'} {o : Manifold.Orientation I S} {o' : Manifold.Orientation I' S'}
    (f : Iso o (M : Set S) o' M') :
    f.toDiffeomorph '' (punctured M : Set S) = (punctured M' : Set S') :=
  (image_compl_eq f.toDiffeomorph.bijective).trans (congrArg compl f.image_eq)

/-- The inclusion of the punctured surface preserves the orientation, and the orientation is the
only one with this property. -/
theorem preserves_iff_eq_puncturedOrientation [FiniteDimensional ℝ E] [IsManifold I 1 S]
    (o : Manifold.Orientation I S) (M : Finset S) (o' : Manifold.Orientation I (punctured M)) :
    o'.Preserves o ((↑) : punctured M → S) ↔ o' = puncturedOrientation o M :=
  ⟨ManifoldOrientation.InducedSanity.restrict_unique o _ o', fun h =>
    h ▸ ManifoldOrientation.InducedSanity.restrict_preserves o _⟩

omit [T1Space S] in
/-- A marked surface is unpunctured exactly when no point of it is a puncture. -/
theorem isUnpunctured_iff_forall_not_isPuncture (M : Finset S) :
    IsUnpunctured I M ↔ ∀ p, ¬ MarkedSurface.IsPuncture I M p := by
  refine forall_congr' fun p => ?_
  rw [MarkedSurface.IsPuncture, not_and]
  exact imp_congr_right fun _ => (I.isBoundaryPoint_iff_not_isInteriorPoint p)

end Surface

section CompactSurface

universe u

variable {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  [ChartedSpace (EuclideanHalfSpace 2) K] [IsManifold (𝓡∂ 2) ∞ K]

/-- A compact oriented surface without a non-empty finite set of marked points is a punctured
bordered surface exactly when every component of its boundary has a marked point. -/
theorem isPuncturedBordered_iff (o : Manifold.Orientation (𝓡∂ 2) K) {M : Finset K}
    (hM : M.Nonempty) :
    Surface.IsPuncturedBordered (puncturedOrientation o M) ↔ ∀ y ∈ (𝓡∂ 2).boundary K,
      ∃ p ∈ M, p ∈ connectedComponentIn ((𝓡∂ 2).boundary K) y := by
  rw [Surface.PuncturedBorderedSanity.isPuncturedBordered_iff_of_diffeomorph M.finite_toSet hM
    (U := punctured M) rfl (Diffeomorph.refl (𝓡∂ 2) _ ∞)
    ((preserves_iff_eq_puncturedOrientation o M _).2 rfl)]
  exact forall₂_congr fun y _ =>
    ⟨fun ⟨p, hp, hpM⟩ => ⟨p, hpM, hp⟩, fun ⟨p, hpM, hp⟩ => ⟨p, hp, hpM⟩⟩

end CompactSurface

/-- The closed disc without finitely many points is a punctured bordered surface exactly when one of
them lies on the boundary circle; with `n ≥ 1` points on the circle and none inside it is the ideal
polygon with `n` sides. -/
theorem isPuncturedBordered_closedBall_iff {M : Finset (Manifold.ClosedBall 2)}
    (hM : M.Nonempty) :
    Surface.IsPuncturedBordered (puncturedOrientation (Manifold.ClosedBall.orientation 2) M) ↔
      ∃ p ∈ M, ‖p.val‖ = 1 := by
  rw [puncturedOrientation, ManifoldOrientation.InducedSanity.restrict_eq_restrictOpens]
  exact Surface.PuncturedBorderedSanity.isPuncturedBordered_closedBall_compl_iff M.finite_toSet hM

/-- Link: a generalized marked surface of the library, compact, connected and oriented, is a marked
surface in the sense of the library exactly when it is unpunctured. -/
theorem isMarkedSurface_iff_isUnpunctured {F : Type*} [TopologicalSpace F] [T2Space F]
    [SecondCountableTopology F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    (S : Skein.GeneralizedMarkedSurface F) : S.IsMarkedSurface ↔ IsUnpunctured (𝓡∂ 2) S.marked :=
  Iff.rfl

/-- The closed half-plane marked at the origin, a boundary point, is unpunctured. -/
theorem isUnpunctured_halfPlane :
    IsUnpunctured (𝓡∂ 2) ({⟨0, le_refl _⟩} : Finset (EuclideanHalfSpace 2)) := by
  intro p hp
  rw [Finset.mem_singleton.1 hp]
  have h : (𝓡∂ 2) (⟨0, le_refl _⟩ : EuclideanHalfSpace 2) ∈ frontier (range (𝓡∂ 2)) := by
    rw [frontier_range_modelWithCornersEuclideanHalfSpace]
    exact rfl
  exact h

/-- The plane with a marked point is not unpunctured: it has no boundary. -/
theorem not_isUnpunctured_plane (p : ℂ) : ¬ IsUnpunctured 𝓘(ℝ, ℂ) {p} := by
  intro h
  have h' := h p (Finset.mem_singleton_self p)
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h'
  exact h'

end Published2.MarkedSurface.PuncturedSanity
