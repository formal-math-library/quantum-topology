/-
The round propagator of the three-sphere in stereographic coordinates.
-/
import Canon.Lemmas.Knot.GaussLinking
import Canon.Lemmas.Knot.SphereBridge
import Canon.Lemmas.Knot.StereographicEquivalence
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.PropagatorModels.GaussForm
import Canon.Lemmas.Manifold3.KKT.Transport.Propagator
import Canon.RozanskyWitten.Proofs.RWKKT.Links.SphereEnd

/-!
# The round propagator of the three-sphere

The unit sphere of four-space is the one-point compactification of three-space with two charts,
through the inverse stereographic projection.  The image of Gauss's form is a propagator of the
unit sphere for the image of the translations, with the pole at infinity, and in stereographic
coordinates it is the solid angle form of the difference of the points.

## Main definitions and results

* `sphereModel`: the diffeomorphism.
* `roundPropagator`, `roundFraming`, `isPropagator_roundPropagator`.
* `roundPropagator_stereoInv`: its values in stereographic coordinates.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace ConjectureProofs.RWKKT.Propagators

open Manifold Knot
open Manifold.PropagatorWitnesses (end₃ inv₃ chartX chartW)
attribute [local instance] PropagatorWitnesses.chartedSpace PropagatorWitnesses.isManifold

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The three-sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The inverse stereographic projection, with the pole at infinity. -/
def modelToSphere (p : OnePoint E₃) : S3 := p.elim spherePole stereoInv

open Classical in
/-- The stereographic projection, with infinity at the pole. -/
def sphereToModel (y : S3) : OnePoint E₃ :=
  if y = spherePole then OnePoint.infty else ↑(stereoProj (y : EuclideanSpace ℝ (Fin 4)))

theorem sphereToModel_modelToSphere (p : OnePoint E₃) : sphereToModel (modelToSphere p) = p := by
  induction p using OnePoint.rec with
  | infty => exact if_pos rfl
  | coe x =>
    show sphereToModel (stereoInv x) = _
    rw [sphereToModel, if_neg (stereoInv_ne_spherePole x), stereoProj_stereoInv]

theorem modelToSphere_sphereToModel (y : S3) : modelToSphere (sphereToModel y) = y := by
  by_cases hy : y = spherePole
  · rw [sphereToModel, if_pos hy]
    exact hy.symm
  · rw [sphereToModel, if_neg hy]
    exact stereoInv_stereoProj_of_ne_spherePole hy

/-- The inverse stereographic projection in inverted coordinates. -/
def invertedVec (w : E₃) : EuclideanSpace ℝ (Fin 4) :=
  (‖w‖ ^ 2 + 1)⁻¹ • !₂[2 * w 0, 2 * w 1, 2 * w 2, 1 - ‖w‖ ^ 2]

theorem modelToSphere_end₃ (w : E₃) :
    (modelToSphere (end₃ w) : EuclideanSpace ℝ (Fin 4)) = invertedVec w := by
  by_cases hw : w = 0
  · subst hw
    rw [PropagatorWitnesses.end₃_zero]
    ext i
    fin_cases i <;> simp [modelToSphere, spherePole, invertedVec]
  · rw [PropagatorWitnesses.end₃_apply hw]
    show (stereoInv (inv₃ w) : EuclideanSpace ℝ (Fin 4)) = _
    have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
    rw [stereoInv_apply, PropagatorWitnesses.norm_inv₃]
    ext i
    fin_cases i <;>
      simp [invertedVec, EuclideanGeometry.inversion, div_eq_mul_inv] <;> field_simp <;> ring

theorem contMDiff_modelToSphere : ContMDiff (𝓡 3) (𝓡 3) ∞ modelToSphere := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  intro p
  have key : ∀ (F : E₃ → S3), ContMDiff (𝓡 3) (𝓡 3) ∞ F →
      (∀ᶠ q in 𝓝 p, modelToSphere q = F (chartAt E₃ p q)) →
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ modelToSphere p := fun F hF he =>
    ((hF _).comp p (contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas p) (mem_chart_source E₃ p))).congr_of_eventuallyEq he
  induction p using OnePoint.rec with
  | infty =>
    refine key (fun w => modelToSphere (end₃ w)) ?_ ?_
    · have hv : ContDiff ℝ ∞ fun w : E₃ => invertedVec w := by
        refine (((contDiff_norm_sq ℝ).add contDiff_const).inv fun x => by positivity).smul
          (contDiff_euclidean.2 fun i => ?_)
        have hc : ∀ j : Fin 3, ContDiff ℝ ∞ fun x : E₃ => x j :=
          fun j => contDiff_euclidean.1 contDiff_id j
        fin_cases i
        · exact contDiff_const.mul (hc 0)
        · exact contDiff_const.mul (hc 1)
        · exact contDiff_const.mul (hc 2)
        · exact contDiff_const.sub (contDiff_norm_sq ℝ)
      exact (ContMDiff.codRestrict_sphere (contMDiff_iff_contDiff.2 hv)
        fun w => modelToSphere_end₃ w ▸ (modelToSphere (end₃ w)).2).congr
        fun w => Subtype.ext (modelToSphere_end₃ w)
    · filter_upwards [(chartAt E₃ (OnePoint.infty : OnePoint E₃)).open_source.mem_nhds
        (mem_chart_source E₃ _)] with q hq
      exact congrArg modelToSphere ((chartAt E₃ (OnePoint.infty : OnePoint E₃)).left_inv hq).symm
  | coe x =>
    refine key stereoInv contMDiff_stereoInv ?_
    filter_upwards [OnePoint.isOpen_range_coe.mem_nhds (mem_range_self x)] with q hq
    obtain ⟨y, rfl⟩ := hq
    exact congrArg stereoInv (PropagatorWitnesses.chartX_coe y).symm

theorem contMDiff_sphereToModel : ContMDiff (𝓡 3) (𝓡 3) ∞ sphereToModel := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  intro y
  by_cases hy : y = spherePole
  · set F : EuclideanSpace ℝ (Fin 4) → E₃ :=
      fun z => (1 + z 3)⁻¹ • !₂[z 0, z 1, z 2] with hFdef
    have h3 : (y : EuclideanSpace ℝ (Fin 4)) 3 = 1 := by
      rw [hy]
      simp [spherePole]
    have hc : ∀ j : Fin 4, ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 4) => z j :=
      fun j => contDiff_euclidean.1 contDiff_id j
    have hF : ContDiffAt ℝ ∞ F (y : EuclideanSpace ℝ (Fin 4)) := by
      refine ((contDiffAt_const.add (hc 3).contDiffAt).inv (by rw [h3]; norm_num)).smul
        (ContDiff.contDiffAt (contDiff_euclidean.2 fun i => ?_))
      fin_cases i
      exacts [hc 0, hc 1, hc 2]
    have hG : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun z : S3 => end₃ (F z)) y :=
      (PropagatorWitnesses.contMDiff_end₃ _).comp y
        (hF.contMDiffAt.comp y (contMDiff_coe_sphere (n := 3) y))
    refine hG.congr_of_eventuallyEq ?_
    have hcont : Continuous fun z : S3 => (z : EuclideanSpace ℝ (Fin 4)) 3 := by fun_prop
    filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds (show (-1 : ℝ) <
      (y : EuclideanSpace ℝ (Fin 4)) 3 by rw [h3]; norm_num))] with z hz
    have hz0 : ‖(z : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by simp
    rw [norm_sq_eq_sum_four] at hz0
    by_cases hzp : z = spherePole
    · rw [sphereToModel, if_pos hzp, hzp, show F (spherePole : S3) = 0 from ?_,
        PropagatorWitnesses.end₃_zero]
      ext i
      fin_cases i <;> simp [hFdef, spherePole]
    · have h1 : (z : EuclideanSpace ℝ (Fin 4)) 3 < 1 := by
        have hne := apply_three_ne_one_of_ne_spherePole hzp
        exact lt_of_le_of_ne (by nlinarith) hne
      have hne : F z ≠ 0 := fun h0 => by
        have e : ∀ j : Fin 3, F z j = 0 := fun j => by rw [h0]; rfl
        have e0 := e 0
        have e1 := e 1
        have e2 := e 2
        simp [hFdef, (by linarith : (1 : ℝ) + (z : EuclideanSpace ℝ (Fin 4)) 3 ≠ 0)] at e0 e1 e2
        rw [e0, e1, e2] at hz0
        nlinarith
      rw [sphereToModel, if_neg hzp, PropagatorWitnesses.end₃_apply hne, OnePoint.coe_eq_coe]
      have hn : ‖F z‖ ^ 2 = (1 - (z : EuclideanSpace ℝ (Fin 4)) 3) /
          (1 + (z : EuclideanSpace ℝ (Fin 4)) 3) := by
        rw [norm_sq_eq_sum_three, eq_div_iff (by linarith)]
        have : (1 : ℝ) + (z : EuclideanSpace ℝ (Fin 4)) 3 ≠ 0 := by linarith
        simp [hFdef]
        field_simp
        linarith
      show _ = EuclideanGeometry.inversion 0 1 (F z)
      simp only [EuclideanGeometry.inversion, dist_zero_right, vsub_eq_sub, sub_zero,
        vadd_eq_add, add_zero, div_pow, one_pow, hn]
      have : (1 : ℝ) + (z : EuclideanSpace ℝ (Fin 4)) 3 ≠ 0 := by linarith
      have : (1 : ℝ) - (z : EuclideanSpace ℝ (Fin 4)) 3 ≠ 0 := by linarith
      ext i
      fin_cases i <;> simp [stereoProj, hFdef] <;> field_simp
  · have h : ContMDiffAt (𝓡 3) (𝓡 3) ∞
        (fun z : S3 => ((stereoProj (z : EuclideanSpace ℝ (Fin 4)) : E₃) : OnePoint E₃)) y := by
      have hc : ContMDiffAt (𝓡 3) (𝓡 3) ∞ ((↑) : E₃ → OnePoint E₃)
          (stereoProj (y : EuclideanSpace ℝ (Fin 4))) :=
        (contMDiffOn_chart_symm (I := 𝓡 3) (n := ∞)
          (x := ((0 : E₃) : OnePoint E₃))).contMDiffAt
          (by simp [PropagatorWitnesses.chartAt_coe, chartX])
      exact hc.comp y ((contMDiffOn_stereoProj_coe y hy).contMDiffAt
        (isOpen_compl_singleton.mem_nhds hy))
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz
    rw [sphereToModel, if_neg (mem_compl_singleton_iff.1 hz)]

/-- The one-point compactification of three-space with its two charts is the unit sphere. -/
def sphereModel : OnePoint E₃ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 where
  toFun := modelToSphere
  invFun := sphereToModel
  left_inv := sphereToModel_modelToSphere
  right_inv := modelToSphere_sphereToModel
  contMDiff_toFun := contMDiff_modelToSphere
  contMDiff_invFun := contMDiff_sphereToModel

theorem sphereModel_coe (x : E₃) : sphereModel (x : OnePoint E₃) = stereoInv x := rfl

theorem preserves_sphereModel :
    PropagatorWitnesses.orientation.Preserves (Manifold.sphereOrientation 3) sphereModel := by
  intro p
  have h0 : PropagatorWitnesses.orientation.PreservesAt (Manifold.sphereOrientation 3)
      sphereModel ((0 : E₃) : OnePoint E₃) := by
    obtain ⟨A, hA, hAo⟩ := Knot.preserves_stereoInv 0
    refine ⟨A, fun v => ?_, hAo⟩
    refine (hA v).trans ?_
    show mfderiv (𝓡 3) (𝓡 3) (sphereModel ∘ ((↑) : E₃ → OnePoint E₃)) (0 : E₃) v = _
    rw [mfderiv_comp (0 : E₃) (sphereModel.mdifferentiable (by simp) _)
        (PropagatorWitnesses.hasMFDerivAt_coe 0).mdifferentiableAt,
      (PropagatorWitnesses.hasMFDerivAt_coe 0).mfderiv]
    rfl
  exact h0.of_isPreconnected_of_isLocalDiffeomorphAt ENat.LEInfty.out isPreconnected_univ
    (fun y _ => sphereModel.isLocalDiffeomorph y) (mem_univ _) (mem_univ p)

/-- In the model the end at the pole is the end at infinity. -/
theorem sphereModel_end₃ : ⇑sphereModel ∘ end₃ = sphereEnd := by
  funext w
  by_cases hw : w = 0
  · rw [sphereEnd, if_pos hw, hw, Function.comp_apply, PropagatorWitnesses.end₃_zero]
    rfl
  · rw [sphereEnd, if_neg hw, Function.comp_apply, PropagatorWitnesses.end₃_apply hw]
    rfl

theorem sphereEnd_zero : sphereEnd 0 = spherePole := by
  rw [← sphereModel_end₃, Function.comp_apply, PropagatorWitnesses.end₃_zero]
  rfl

/-- The translations of three-space on the sphere off the pole. -/
def roundFraming : (p : S3) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p :=
  mapFraming sphereModel (by simp) PropagatorSanity.sphereFrame

/-- The round propagator of the sphere. -/
def roundPropagator :
    (p : S3 × S3) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ :=
  formImage sphereModel PropagatorSanity.sphereForm

/-- **The round propagator is a propagator.** -/
theorem isPropagator_roundPropagator :
    IsPropagator (Manifold.sphereOrientation 3) sphereEnd 1 roundFraming roundPropagator :=
  sphereModel_end₃ ▸
    PropagatorSanity.sphereForm_isPropagator.image sphereModel preserves_sphereModel

/-- The round framing consists of the translations off the pole. -/
theorem roundFraming_stereoInv (x v : E₃) :
    (roundFraming (stereoInv x) v : E₃) = mfderiv (𝓡 3) (𝓡 3) stereoInv x v := by
  refine (mapFraming_apply sphereModel (by simp) PropagatorSanity.sphereFrame
    (x : OnePoint E₃) v).trans ?_
  have h := mfderiv_comp x (sphereModel.mdifferentiable (by simp) (x : OnePoint E₃))
    (PropagatorWitnesses.hasMFDerivAt_coe x).mdifferentiableAt
  rw [(PropagatorWitnesses.hasMFDerivAt_coe x).mfderiv] at h
  exact (congrArg (fun F : E₃ →L[ℝ] E₃ => F v) h).symm

/-- In stereographic coordinates the round propagator is the solid angle form of the
difference. -/
theorem roundPropagator_stereoInv (x y a b a' b' : E₃) :
    roundPropagator (stereoInv x, stereoInv y)
        ![(mfderiv (𝓡 3) (𝓡 3) stereoInv x a, mfderiv (𝓡 3) (𝓡 3) stereoInv y b),
          (mfderiv (𝓡 3) (𝓡 3) stereoInv x a', mfderiv (𝓡 3) (𝓡 3) stereoInv y b')] =
      solidAngleForm (y - x) ![b - a, b' - a'] := by
  have hs : ∀ z : E₃, sphereModel.symm (stereoInv z) = (z : OnePoint E₃) := fun z => by
    rw [← sphereModel_coe, sphereModel.symm_apply_apply]
  have hd : ∀ z v : E₃, (mfderiv (𝓡 3) (𝓡 3) sphereModel.symm (stereoInv z)
      (mfderiv (𝓡 3) (𝓡 3) stereoInv z v) : E₃) = v := fun z v => by
    have h := mfderiv_comp z (sphereModel.symm.mdifferentiable (by simp) (stereoInv z))
      ((contMDiff_stereoInv z).mdifferentiableAt (by simp))
    rw [show (sphereModel.symm ∘ stereoInv : E₃ → OnePoint E₃) = (↑) from funext hs,
      (PropagatorWitnesses.hasMFDerivAt_coe z).mfderiv] at h
    exact (congrArg (fun F : E₃ →L[ℝ] E₃ => F v) h).symm
  refine (formImage_apply sphereModel _ _ _ _).trans ?_
  rw [hs x, hs y]
  show solidAngleForm (PropagatorSanity.displacement (x, y))
    (⇑(fderiv ℝ PropagatorSanity.displacement (x, y)) ∘ _) = _
  rw [show fderiv ℝ PropagatorSanity.displacement (x, y) =
      ContinuousLinearMap.snd ℝ E₃ E₃ - ContinuousLinearMap.fst ℝ E₃ E₃ from
    (ContinuousLinearMap.snd ℝ E₃ E₃ - ContinuousLinearMap.fst ℝ E₃ E₃).fderiv]
  refine congrArg _ (funext fun i => ?_)
  fin_cases i <;> exact congrArg₂ (fun u v : E₃ => u - v) (hd y _) (hd x _)

end ConjectureProofs.RWKKT.Propagators

end
