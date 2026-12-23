/-
Tests for the orientation of the interior of an oriented manifold with boundary.
-/
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Published2.ManifoldOrientation.Induced.Sanity
import Canon.Published2.ManifoldOrientation.Interior

/-!
# Tests for the orientation of the interior

The inclusion preserves orientation and determines the orientation of the interior; local
diffeomorphisms into the interior; manifolds without boundary; the open half-space; the reversed
orientation.
-/

namespace Published2.ManifoldOrientation.InteriorSanity

open scoped Manifold
open Module TopologicalSpace

universe u v u' v'

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Property. The inclusion of the interior preserves orientation. -/
theorem interior_preserves (o : Manifold.Orientation I M) :
    (interior o).Preserves o Subtype.val :=
  InducedSanity.restrict_preserves o _

/-- Property. It is the only orientation of the interior for which the inclusion preserves
orientation. -/
theorem interior_unique (o : Manifold.Orientation I M)
    (o' : Manifold.Orientation I (⟨I.interior M, I.isOpen_interior one_ne_zero⟩ : Opens M))
    (h : o'.Preserves o Subtype.val) : o' = interior o :=
  InducedSanity.restrict_unique o _ o' h

/-- Value. At an interior point it is the orientation of the tangent space of the manifold. -/
theorem interior_toFun (o : Manifold.Orientation I M)
    (x : (⟨I.interior M, I.isOpen_interior one_ne_zero⟩ : Opens M)) :
    (interior o).toFun x = o.toFun (x : M) :=
  InducedSanity.restrict_toFun o _ x

/-- Example. In the open half-space `{x | 0 < x₀}`, the interior of the closed half-space with its
standard orientation, a basis of the tangent space is positive exactly when the determinant of the
matrix of its coordinates is. -/
theorem interior_halfSpace_positive_iff {n : ℕ} [NeZero n]
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n)))
    (x : (⟨(𝓡∂ n).interior (EuclideanHalfSpace n), (𝓡∂ n).isOpen_interior one_ne_zero⟩ :
      Opens (EuclideanHalfSpace n))) :
    b.orientation = (interior (halfSpace n)).toFun x ↔
      0 < (Matrix.of fun a c : Fin n =>
        b (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm c) a).det := by
  rw [interior_toFun]
  exact InducedSanity.halfSpace_positive_iff b x.1

/-- Property. The interior of a manifold without boundary is the whole manifold, with the same
orientation at every point. -/
theorem interior_of_boundaryless [BoundarylessManifold I M] (o : Manifold.Orientation I M) (x : M) :
    ∃ h : x ∈ I.interior M, (interior o).toFun ⟨x, h⟩ = o.toFun x :=
  ⟨BoundarylessManifold.isInteriorPoint, interior_toFun o _⟩

/-- Link. A map `f` of class `C¹` from another oriented manifold, which may have another model, into
the interior preserves orientation exactly when it does so as a map into `M`. -/
theorem preserves_interior_iff {E' H' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {N : Type v'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' 1 N]
    (o : Manifold.Orientation I M) (o' : Manifold.Orientation I' N)
    (f : N → (⟨I.interior M, I.isOpen_interior one_ne_zero⟩ : Opens M)) (hf : ContMDiff I' I 1 f) :
    o'.Preserves (interior o) f ↔ o'.Preserves o fun y => (f y : M) := by
  refine forall_congr' fun y => exists_congr fun A => ?_
  have hd : mfderiv I' I (fun y => (f y : M)) y = mfderiv I' I f y := by
    refine (mfderiv_comp y (contMDiff_subtype_val.mdifferentiableAt one_ne_zero)
      (hf.mdifferentiableAt one_ne_zero)).trans ?_
    rw [Manifold.mfderiv_opens_subtype_val]
    exact ContinuousLinearMap.id_comp _
  rw [hd, interior_toFun]
  exact Iff.rfl

/-- Property. An orientation of a manifold with boundary is determined by that of the interior. -/
theorem interior_injective :
    Function.Injective (interior : Manifold.Orientation I M → _) := by
  intro o o' h
  refine Manifold.Orientation.ext fun x => ?_
  refine (Manifold.Orientation.toFun_eq_or_eq_neg o o' x).resolve_right fun hx => ?_
  obtain ⟨y, hy, hyi⟩ := (I.dense_interior (M := M)).inter_open_nonempty _
    (Manifold.Orientation.isOpen_setOf_eq_neg o o') ⟨x, hx⟩
  have h1 : o.toFun y = o'.toFun y := (interior_toFun o ⟨y, hyi⟩).symm.trans
    ((congrArg (fun o => o.toFun (⟨y, hyi⟩ : (⟨I.interior M, I.isOpen_interior one_ne_zero⟩ :
      Opens M))) h).trans (interior_toFun o' ⟨y, hyi⟩))
  exact Module.Ray.ne_neg_self _ (h1.symm.trans hy)

/-- Non-example. The reversed orientation of the interior of a manifold that has interior points is
not the inherited one. -/
theorem neg_interior_ne (o : Manifold.Orientation I M) (x : M) (hx : x ∈ I.interior M) :
    -interior o ≠ interior o := by
  have : Nonempty (⟨I.interior M, I.isOpen_interior one_ne_zero⟩ : Opens M) := ⟨⟨x, hx⟩⟩
  exact InducedSanity.neg_restrict_ne o _

end Published2.ManifoldOrientation.InteriorSanity
