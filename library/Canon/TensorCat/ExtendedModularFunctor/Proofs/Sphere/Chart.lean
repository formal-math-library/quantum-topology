/-
The sphere as the compactified plane, agreeing near the origin with the central projection.
-/
import Canon.Lemmas.Bordism.StereographicSphere
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Surface.PreservesOrientation
import Canon.Lemmas.Topology.LocalDegree
import Canon.Lemmas.BordismPresentation.ModularFunctor.HomeomorphPreservesAt
import Canon.DGGPR.Proofs.Spanning.Neck.RowSphere
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Blend

/-!
# The sphere as the compactified plane

The sphere is identified with the compactified complex plane in such a way that a point `w` with
`|w| ≤ 2` goes to its central projection from the centre, the plane being tangent at
`(0, -1, 0)` with its real axis along the first and its imaginary axis along the third axis of
space.

## Main definitions

* `BordismPresentation.ModularFunctor.spherePoint`, `sphereModel`.

## Main results

* `BordismPresentation.ModularFunctor.spherePoint_eq_planePoint`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Module BordismB
open DGGPR.Spanning (planePoint)

noncomputable section

namespace BordismPresentation.ModularFunctor

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The rotation of space taking the third axis to the negative second one and fixing the first. -/
def frontRotation : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := !₂[x 0, -x 2, x 1]
  invFun x := !₂[x 0, x 2, -x 1]
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    congr 1
    simp
    ring

@[simp]
theorem frontRotation_apply (x : EuclideanSpace ℝ (Fin 3)) :
    frontRotation x = !₂[x 0, -x 2, x 1] :=
  rfl

theorem det_frontRotation : 0 < LinearMap.det (frontRotation.toLinearEquiv :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply]

/-- The rotation on the sphere. -/
def frontTurn : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
    (ClosedOrientedManifold.sphere 2).carrier where
  toEquiv := Manifold.sphereEquiv frontRotation
  contMDiff_toFun := (Manifold.contMDiff_sphereEquiv (n := 2) frontRotation).of_le le_top
  contMDiff_invFun := (Manifold.contMDiff_sphereEquiv (n := 2) frontRotation.symm).of_le le_top

theorem preserves_frontTurn : (ClosedOrientedManifold.sphere 2).orientation.Preserves
    (ClosedOrientedManifold.sphere 2).orientation frontTurn :=
  (Manifold.preserves_sphereEquiv_iff 2 frontRotation).2 det_frontRotation

/-- The point of the sphere over a point of the plane. -/
def spherePoint (w : ℂ) : (ClosedOrientedManifold.sphere 2).carrier :=
  frontTurn (StereoSphere.finite (blend w))

/-- The plane with a point at infinity is the sphere. -/
def sphereModel : OnePoint ℂ ≃ₜ (ClosedOrientedManifold.sphere 2).carrier :=
  blendDiffeomorph.toHomeomorph.onePointCongr.trans
    (StereoSphere.model.trans frontTurn.toHomeomorph)

@[simp]
theorem sphereModel_coe (w : ℂ) : sphereModel (w : OnePoint ℂ) = spherePoint w :=
  rfl

/-- The point at infinity of the sphere. -/
def spherePole : (ClosedOrientedManifold.sphere 2).carrier :=
  sphereModel OnePoint.infty

theorem injective_spherePoint : Injective spherePoint := fun _ _ h =>
  OnePoint.coe_injective (sphereModel.injective h)

theorem spherePoint_ne_pole (w : ℂ) : spherePoint w ≠ spherePole := fun h =>
  OnePoint.coe_ne_infty w (sphereModel.injective h)

theorem eq_pole_or_exists (x : (ClosedOrientedManifold.sphere 2).carrier) :
    x = spherePole ∨ ∃ w, spherePoint w = x := by
  obtain ⟨y, rfl⟩ := sphereModel.surjective x
  induction y using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe w => exact Or.inr ⟨w, rfl⟩

theorem isOpenEmbedding_spherePoint : Topology.IsOpenEmbedding spherePoint :=
  sphereModel.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe

/-- Where `|w| ≤ 2` the point is the central projection. -/
theorem spherePoint_eq_planePoint {w : ℂ} (h : ‖w‖ ≤ 2) :
    spherePoint w = planePoint (w.re, w.im) := by
  refine Subtype.ext ?_
  show frontRotation (StereoSphere.vec (Surface.CircleDomain.planeEquiv (blend w))) = _
  rw [blend_of_norm_le h, DGGPR.Spanning.coe_planePoint]
  have hn : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hn, show 1 + (w.re ^ 2 + w.im ^ 2) = 1 + w.re ^ 2 + w.im ^ 2 by ring]
  have hs := Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 1 + w.re ^ 2 + w.im ^ 2)
  have hs2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + w.re ^ 2 + w.im ^ 2)
  generalize √(1 + w.re ^ 2 + w.im ^ 2) = s at hs hs2 ⊢
  have hv : Surface.CircleDomain.planeEquiv ((1 + s)⁻¹ • w) =
      !₂[(1 + s)⁻¹ * w.re, (1 + s)⁻¹ * w.im] := by
    rw [map_smul]
    ext i
    fin_cases i <;>
      simp [Surface.CircleDomain.planeEquiv, Complex.orthonormalBasisOneI_repr_apply]
  rw [hv]
  ext i
  fin_cases i <;> simp [StereoSphere.vec] <;> field_simp <;>
    first
    | linear_combination w.re * hs2
    | linear_combination (-w.re) * hs2
    | linear_combination w.im * hs2
    | linear_combination (-w.im) * hs2
    | linear_combination (s + 1) * hs2
    | linear_combination (-(s + 1)) * hs2

theorem contMDiff_spherePoint : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ spherePoint :=
  frontTurn.contMDiff.comp ((StereoSphere.contMDiff_proj.comp
    Surface.CircleDomain.planeEquiv.contDiff.contMDiff).comp contDiff_blend.contMDiff)

theorem isLocalDiffeomorph_stereoFinite :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ StereoSphere.finite := by
  intro w
  have hfin : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ StereoSphere.finite :=
    StereoSphere.contMDiff_proj.comp Surface.CircleDomain.planeEquiv.contDiff.contMDiff
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hfin y) ?_
  obtain ⟨A, hA, -⟩ := StereoSphere.preservesAt_proj (Surface.CircleDomain.planeEquiv w)
  have he : mfderiv 𝓘(ℝ, ℂ) (𝓡 2) StereoSphere.finite w =
      (mfderiv (𝓡 2) (𝓡 2) StereoSphere.proj (Surface.CircleDomain.planeEquiv w)).comp
        (fderiv ℝ Surface.CircleDomain.planeEquiv w) := by
    rw [StereoSphere.finite, mfderiv_comp w
      (StereoSphere.contMDiff_proj.mdifferentiable (by simp) _)
      (Surface.CircleDomain.planeEquiv.differentiableAt.mdifferentiableAt), mfderiv_eq_fderiv]
    rfl
  have hp : fderiv ℝ (⇑Surface.CircleDomain.planeEquiv) w =
      (Surface.CircleDomain.planeEquiv.toContinuousLinearEquiv : ℂ →L[ℝ] _) :=
    Surface.CircleDomain.planeEquiv.toContinuousLinearEquiv.fderiv
  let B : ℂ → EuclideanSpace ℝ (Fin 2) := fun v => A (Surface.CircleDomain.planeEquiv v)
  have hB : Bijective B := A.bijective.comp Surface.CircleDomain.planeEquiv.bijective
  suffices ∀ v, mfderiv 𝓘(ℝ, ℂ) (𝓡 2) StereoSphere.finite w v = B v from
    (funext this : _ = B) ▸ hB
  exact fun v => (DFunLike.congr_fun he v).trans ((congrArg
    (mfderiv (𝓡 2) (𝓡 2) StereoSphere.proj
    (Surface.CircleDomain.planeEquiv w)) (DFunLike.congr_fun hp v)).trans (hA _).symm)

theorem isLocalDiffeomorph_spherePoint : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ spherePoint :=
  fun w => (isLocalDiffeomorph_blend w).comp _ _
    ((isLocalDiffeomorph_stereoFinite _).comp _ _ (frontTurn.isLocalDiffeomorph _))

/-- The map from the plane preserves orientation. -/
theorem preservesOrientationAt_spherePoint (w : ℂ) :
    Surface.PreservesOrientationAt (ClosedOrientedManifold.sphere 2).orientation spherePoint w :=
  Surface.PreservesOrientationAt.comp_homeomorph (h := frontTurn.toHomeomorph)
    ((StereoSphere.preservesOrientationAt_model _).comp_right
      (isOrientationPreservingAt_of_hasFDerivAt
        (contDiff_blend.differentiable (by simp) w).hasFDerivAt
        (Eventually.of_forall fun y => contDiff_blend.continuous.continuousAt)
        (det_fderiv_blend_pos w)))
    (StereoSphere.isEmbedding_finite.continuous.comp contDiff_blend.continuous).continuousAt
    ((preserves_iff_homeomorphPreserves frontTurn).1 preserves_frontTurn)

end BordismPresentation.ModularFunctor

end
