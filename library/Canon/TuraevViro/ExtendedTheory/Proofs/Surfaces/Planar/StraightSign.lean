/-
The orientation of a straightened surface in the plane.
-/
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.HomeomorphLocalDegree
import Canon.Lemmas.Manifold.PlanarChart
import Canon.Lemmas.PlanarDomain.Orientation
import Canon.Lemmas.Topology.LocalDegreeTransport
import Canon.Lemmas.Topology.PlanarChartSign
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.StraightCoherence

/-!
# The orientation of a straightened surface

A homeomorphism of the plane which is the identity outside a bounded set preserves orientation,
and so does the linear change between two models of a surface which both preserve it.

## Main results

* `TuraevViro.Surfaces.isOrientationPreservingAt_of_bounded_support`: bounded supports.
* `TuraevViro.Surfaces.det_pos_of_preserves`: linear changes between oriented models.
-/

open Function Set Filter AbstractSimplicialComplex Manifold
open scoped Topology Manifold

noncomputable section

namespace TuraevViro.Surfaces

/-- A homeomorphism of the plane with bounded support, and its inverse, preserve orientation. -/
theorem isOrientationPreservingAt_of_bounded_support (h : ℂ ≃ₜ ℂ) {R : ℝ}
    (hR : ∀ z : ℂ, R ≤ ‖z‖ → h z = z) (z : ℂ) : IsOrientationPreservingAt h.symm z := by
  let x : ℂ := ((|R| + 1 : ℝ) : ℂ)
  have hx : R < ‖x‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [le_abs_self R]
  have hid : ∀ᶠ y in 𝓝 x, h.symm y = y :=
    (continuous_norm.continuousAt.eventually_const_lt hx).mono fun y hy =>
      h.symm_apply_eq.2 (hR y hy.le).symm
  have h1 : IsOrientationPreservingAt h.symm x :=
    (isOrientationPreservingAt_id x).congr (hid.mono fun y hy => hy.symm)
  have h2 : Complex.localSign h.symm z = Complex.localSign h.symm x :=
    Complex.localSign_eq_of_isPreconnected isOpen_univ h.symm.continuous.continuousOn
      h.symm.injective.injOn isPreconnected_univ subset_rfl (mem_univ z) (mem_univ x)
  by_contra hz
  norm_num [Complex.localSign, h1, hz] at h2

/-- The coordinates `a + b i` preserve the standard orientations. -/
theorem preservesAt_planeToComplex (x : EuclideanSpace ℝ (Fin 2)) :
    (Orientation.euclidean 2).PreservesAt PlanarDomain.planeOrientation planeToComplex x := by
  refine ⟨planeToComplex.toLinearEquiv, fun v => ?_, ?_⟩
  · rw [mfderiv_eq_fderiv]
    exact (congrArg (· v) planeToComplex.toContinuousLinearEquiv.fderiv).symm
  · have key : ∀ (h₁ : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = Module.finrank ℝ ℂ)
        (h₂ : 2 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) (h₃ : 2 = Module.finrank ℝ ℂ),
        _root_.Orientation.reindex ℝ ℂ (finCongr h₁) (_root_.Orientation.map _
          planeToComplex.toLinearEquiv (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2))
            (finCongr h₂) (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation)) =
          _root_.Orientation.reindex ℝ ℂ (finCongr h₃) Complex.basisOneI.orientation :=
      fun h₁ h₂ h₃ => by
        rw [← Module.Basis.orientation_reindex, ← Module.Basis.orientation_map,
          ← Module.Basis.orientation_reindex, ← Module.Basis.orientation_reindex]
        congr 1
        refine Module.Basis.eq_of_apply_eq fun i => ?_
        rw [← Complex.toBasis_orthonormalBasisOneI]
        simp [planeToComplex]
    exact key _ _ _

/-- The linear change between two models which both preserve the orientation has positive
determinant. -/
theorem det_pos_of_preserves {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] [IsManifold (𝓡∂ 2) 1 X]
    {o : Manifold.Orientation (𝓡∂ 2) X} {j : X → EuclideanSpace ℝ (Fin 2)} {ι : X → ℂ}
    (hj : ContMDiff (𝓡∂ 2) (𝓡 2) 1 j) (hjo : o.Preserves (Orientation.euclidean 2) j)
    (hιo : o.Preserves PlanarDomain.planeOrientation ι) (x : X)
    (J : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ) (hJ : ∀ y, J (j y) = ι y) :
    0 < LinearMap.det (J.trans planeToComplex.symm.toContinuousLinearEquiv).toLinearMap := by
  set A := J.trans planeToComplex.symm.toContinuousLinearEquiv
  refine (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero.lt_or_gt.resolve_left fun hneg => ?_
  have hA := (Orientation.euclidean_reverses_continuousLinearEquiv_iff A).2 hneg
  have hP := preservesAt_planeToComplex (A (j x))
  have h1 := Orientation.PreservesAt.comp (hA (j x)) (hjo x)
    (A.differentiableAt.mdifferentiableAt) ((hj x).mdifferentiableAt one_ne_zero)
  have h2 : (-o).PreservesAt (Orientation.euclidean 2) (A ∘ j) x :=
    h1.of_neg_right
  have h3 := Orientation.PreservesAt.comp (f := A ∘ j) hP h2
    planeToComplex.toContinuousLinearEquiv.differentiableAt.mdifferentiableAt
    (A.differentiableAt.mdifferentiableAt.comp x ((hj x).mdifferentiableAt one_ne_zero))
  rw [show planeToComplex ∘ A ∘ j = ι from funext fun y => by
    show planeToComplex (planeToComplex.symm (J (j y))) = ι y
    rw [planeToComplex.apply_symm_apply, hJ]] at h3
  exact Orientation.PreservesAt.not_neg (hιo x) h3.of_neg_left

end TuraevViro.Surfaces
