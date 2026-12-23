/-
A gluing followed by the end of an isotopy which fixes the discs.
-/
import Canon.Lemmas.Surface.PointPush.IsotopyOrientation
import Canon.Lemmas.Surface.PreservesOrientation
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Surface.PinchCohomology

/-!
# Gluings pushed by isotopies

A gluing followed by the end of an isotopy of the glued surface which fixes its closed discs is a
gluing again; the collapse is read back along the isotopy, so it induces the same map on first
cohomology.

## Main definitions

* `BordismPresentation.ModularFunctor.pushedGluing G H`: the gluing.
-/

open scoped Manifold ContDiff Topology unitInterval
open AlgebraicTopology BordismB BordismB.ParametrizedSurface Metric Set Function Topology

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {S T : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T)
  (H : C(I × T.surface.carrier, T.surface.carrier))
  (hH : ∀ s, Bijective fun y => H (s, y))

/-- A stage of the isotopy. -/
def isotopyStage (s : I) : T.surface.carrier ≃ₜ T.surface.carrier :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (hH s))
    (H.continuous.comp (continuous_const.prodMk continuous_id))

theorem isotopyStage_apply (s : I) (y : T.surface.carrier) :
    isotopyStage H hH s y = H (s, y) :=
  rfl

variable (hH0 : ∀ y, H (0, y) = y)
  (hcap : ∀ s j z, z ∈ closedBall (0 : ℂ) 1 → H (s, T.disc j z) = T.disc j z)

include hH0 hcap in
/-- The end of the isotopy respects orientation and discs. -/
theorem isDiscHomeo_isotopyStage :
    IsDiscHomeo (_root_.Equiv.refl T.index) (isotopyStage H hH 1) := by
  refine ⟨Surface.homeomorphPreserves_of_isotopy (F := isotopyStage H hH) H.continuous ?_
    (fun _ _ _ => BoundarylessManifold.isInteriorPoint) 1, fun j z hz => hcap 1 j z hz⟩
  exact Homeomorph.ext hH0

/-- **The gluing pushed by the isotopy.** -/
def pushedGluing : Gluing S a b T where
  ne := G.ne
  keep := G.keep
  injective_keep := G.injective_keep
  range_keep := G.range_keep
  toFun := isotopyStage H hH 1 ∘ G.toFun
  continuousOn_toFun := (isotopyStage H hH 1).continuous.comp_continuousOn G.continuousOn_toFun
  image_body := by
    have h := isDiscHomeo_isotopyStage H hH hH0 hcap
    rw [image_comp, G.image_body, body, ← Homeomorph.coe_toEquiv, Equiv.image_compl, image_iUnion]
    refine congrArg compl (iUnion_congr fun j => ?_)
    rw [image_image]
    exact image_congr fun z hz => h.2 j z (ball_subset_closedBall hz)
  toFun_eq_iff x hx y hy := (isotopyStage H hH 1).injective.eq_iff.trans (G.toFun_eq_iff x hx y hy)
  toFun_disc j w hw := by
    rw [comp_apply, G.toFun_disc j w hw]
    exact hcap 1 j w (sphere_subset_closedBall hw)
  preserves φ z hz hc h := by
    refine (G.preserves φ z hz hc h).comp_homeomorph ?_ (isDiscHomeo_isotopyStage H hH hH0 hcap).1
    refine ContinuousAt.comp ?_ hc
    exact G.continuousOn_toFun.continuousAt (Filter.mem_of_superset
      ((isOpen_openBody S).mem_nhds hz)
      (compl_subset_compl.2 (iUnion_mono fun _ => image_mono ball_subset_closedBall)))
  collapse := G.collapse.comp
    ((isotopyStage H hH 1).symm : C(T.surface.carrier, T.surface.carrier))
  collapse_toFun x hx := by
    show G.collapse ((isotopyStage H hH 1).symm (isotopyStage H hH 1 (G.toFun x))) = _
    rw [Homeomorph.symm_apply_apply, G.collapse_toFun x hx]
  collapse_disc j z hz := by
    show G.collapse ((isotopyStage H hH 1).symm (T.disc j z)) = _
    rw [show (isotopyStage H hH 1).symm (T.disc j z) = T.disc j z from
      (isotopyStage H hH 1).injective (by
        rw [Homeomorph.apply_symm_apply, isotopyStage_apply, hcap 1 j z hz]),
      G.collapse_disc j z hz]
  lagrangian_eq := by
    let K : ((isotopyStage H hH 1).symm : C(T.surface.carrier, T.surface.carrier)).Homotopy
        (ContinuousMap.id _) :=
      { toFun := fun p => H (p.1, (isotopyStage H hH 1).symm p.2)
        continuous_toFun := H.continuous.comp
          (continuous_fst.prodMk ((isotopyStage H hH 1).symm.continuous.comp continuous_snd))
        map_zero_left := fun y => hH0 _
        map_one_left := fun y => (isotopyStage H hH 1).apply_symm_apply y }
    rw [singularCohomologyB.map_comp, singularCohomologyB.map_eq_of_homotopic ℝ ℝ 1 ⟨K⟩,
      singularCohomologyB.map_id, LinearMap.id_comp]
    exact G.lagrangian_eq

end BordismPresentation.ModularFunctor

end
