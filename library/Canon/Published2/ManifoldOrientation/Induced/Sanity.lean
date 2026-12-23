/-
Tests for the orientation of an open subset and for the standard orientation of the half-space.
-/
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Manifold.OrientedBoundary.Sanity
import Canon.Published2.ManifoldOrientation.Induced
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Tests for orientations induced by an inclusion

For an open subset: the inclusion preserves orientation and determines the induced orientation,
its values, reversal, open covers, open subsets of Euclidean space, and a reversed orientation
that is not induced.  For the half-space: the same for the inclusion into Euclidean space, the
criterion by the determinant, and the orientation that the half-line and the half-plane give to
their boundaries.
-/

namespace Published2.ManifoldOrientation.InducedSanity

open scoped Manifold
open Module TopologicalSpace

section Restrict

universe u v

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Property. The inclusion of an open subset preserves orientation. -/
theorem restrict_preserves (o : Manifold.Orientation I M) (U : Opens M) :
    (restrict o U).Preserves o (Subtype.val : U → M) :=
  Manifold.Orientation.preserves_comap o _ _ _

/-- Property. The induced orientation is the only one for which the inclusion preserves
orientation. -/
theorem restrict_unique (o : Manifold.Orientation I M) (U : Opens M) (oU : Manifold.Orientation I U)
    (h : oU.Preserves o (Subtype.val : U → M)) : oU = restrict o U :=
  Manifold.Orientation.eq_comap_of_preserves _ _ h

/-- Link. The induced orientation is the restriction that the lemmas of the library use. -/
theorem restrict_eq_restrictOpens (o : Manifold.Orientation I M) (U : Opens M) :
    restrict o U = o.restrictOpens U :=
  (restrict_unique o U _ (o.restrictOpens_preserves U)).symm

/-- Value. The tangent space of an open subset at a point is that of the manifold, with the same
orientation. -/
theorem restrict_toFun (o : Manifold.Orientation I M) (U : Opens M) (x : U) :
    (restrict o U).toFun x = o.toFun (x : M) := by
  rw [restrict_eq_restrictOpens]
  rfl

/-- Property. Reversing the orientation of the manifold reverses that of the open subset. -/
theorem restrict_neg (o : Manifold.Orientation I M) (U : Opens M) :
    restrict (-o) U = -restrict o U :=
  Manifold.Orientation.comap_neg o _ _ _

/-- Non-example. The reversed orientation of a non-empty open subset is not induced. -/
theorem neg_restrict_ne (o : Manifold.Orientation I M) (U : Opens M) [Nonempty U] :
    -restrict o U ≠ restrict o U := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty U›
  exact Module.Ray.ne_neg_self _ (congrArg (fun o => o.toFun x) h).symm

/-- Property. An orientation is determined by those that it induces on the members of an open
cover. -/
theorem eq_of_restrict_eq {ι : Type*} (U : ι → Opens M) (hU : ∀ x : M, ∃ i, x ∈ U i)
    (o o' : Manifold.Orientation I M) (h : ∀ i, restrict o (U i) = restrict o' (U i)) :
    o.toFun = o'.toFun := by
  funext x
  obtain ⟨i, hi⟩ := hU x
  exact (restrict_toFun o (U i) ⟨x, hi⟩).symm.trans
    ((congrArg (fun o => o.toFun (⟨x, hi⟩ : U i)) (h i)).trans (restrict_toFun o' (U i) ⟨x, hi⟩))

end Restrict

/-- Example. In an open subset of Euclidean space, with the orientation that it inherits, a basis
of the tangent space at a point is positive exactly when the determinant of the matrix of its
coordinates is. -/
theorem restrict_euclidean_positive_iff {n : ℕ} (U : Opens (EuclideanSpace ℝ (Fin n)))
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n))) (x : U) :
    b.orientation = (restrict (Manifold.Orientation.euclidean n) U).toFun x ↔
      0 < (Matrix.of fun a c : Fin n =>
        b (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm c) a).det := by
  rw [restrict_toFun]
  exact Manifold.orientation_eq_euclidean_iff b x.1

section HalfSpace

variable {n : ℕ} [NeZero n]

/-- Property. The inclusion of the half-space into Euclidean space preserves orientation. -/
theorem halfSpace_preserves :
    (halfSpace n).Preserves (Manifold.Orientation.euclidean n)
      (Subtype.val : EuclideanHalfSpace n → EuclideanSpace ℝ (Fin n)) := by
  intro x
  refine ⟨LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)), fun v => ?_, ?_⟩
  · exact (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L v)
      ((𝓡∂ n).hasMFDerivAt (x := x)).mfderiv).symm
  · exact (Manifold.Orientation.reindex_finCongr_self _ _).trans
      (Manifold.Orientation.map_refl_apply _)

/-- Property. The standard orientation is the only orientation of the half-space for which the
inclusion into Euclidean space preserves orientation. -/
theorem halfSpace_unique (o : Manifold.Orientation (𝓡∂ n) (EuclideanHalfSpace n))
    (h : o.Preserves (Manifold.Orientation.euclidean n)
      (Subtype.val : EuclideanHalfSpace n → EuclideanSpace ℝ (Fin n))) : o = halfSpace n :=
  h.eq_left halfSpace_preserves

/-- Value. A basis of the tangent space at a point of the half-space is positive exactly when the
determinant of the matrix of its coordinates is. -/
theorem halfSpace_positive_iff
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanHalfSpace n) :
    b.orientation = (halfSpace n).toFun x ↔
      0 < (Matrix.of fun a c : Fin n =>
        b (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm c) a).det :=
  Manifold.orientation_eq_euclidean_iff b 0

end HalfSpace

/-- Example. The end of the half-line `[0, ∞)` is a negative point: with the sign `o` it is the
oriented boundary of the half-line exactly when `o` is opposite to the orientation of the empty
basis. -/
theorem point_isBoundary_halfLine_iff
    (o : Manifold.Orientation (𝓡 0) (EuclideanSpace ℝ (Fin 0))) :
    o.IsBoundary (fun _ => (0 : EuclideanHalfSpace 1)) (halfSpace 1) ↔
      o.toFun 0 = -(Module.finBasis ℝ (EuclideanSpace ℝ (Fin 0))).orientation :=
  Manifold.Orientation.isBoundary_point_halfLine_iff o

/-- Example. The line is the oriented boundary of the half-plane by the map `x ↦ (0, -x)`. -/
theorem line_isBoundary_halfPlane :
    (Manifold.Orientation.euclidean 1).IsBoundary (Manifold.HalfPlane.edge (-1)) (halfSpace 2) :=
  Manifold.Orientation.isBoundary_line_halfPlane

/-- Non-example. By the map `x ↦ (0, x)` the line is not the oriented boundary of the
half-plane. -/
theorem line_not_isBoundary_halfPlane :
    ¬ (Manifold.Orientation.euclidean 1).IsBoundary (Manifold.HalfPlane.edge 1) (halfSpace 2) :=
  Manifold.Orientation.not_isBoundary_line_halfPlane_of_pos one_pos

end Published2.ManifoldOrientation.InducedSanity
