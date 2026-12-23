/-
Homeomorphisms of surfaces which respect the discs, and gluings followed by them.
-/
import Canon.Lemmas.Bordism.SumLagrangian
import Canon.Lemmas.BordismPresentation.ModularFunctor.HomeomorphPreservesAt
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Attach.PairSphere
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Orientation
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Surface.PinchCohomology
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Surface.SumSurface

/-!
# Homeomorphisms which respect the discs

A homeomorphism of connected capped surfaces which carries disc to disc preserves orientation, as
the discs do.  A gluing followed by such a homeomorphism of the glued surface is a gluing.

## Main results

* `StatementNotions.HoledTorus.isDiscHomeo_of_disc`
* `StatementNotions.HoledTorus.exists_gluing_comp`
-/

open Set Metric AlgebraicTopology
open BordismB BordismB.ParametrizedSurface BordismPresentation.ModularFunctor

noncomputable section

namespace StatementNotions.HoledTorus

variable {S T T' : ParametrizedSurface}

/-- A homeomorphism of a connected surface which carries disc to disc preserves orientation. -/
theorem isDiscHomeo_of_disc [ConnectedSpace S.surface.carrier] {σ : S.index ≃ T.index}
    {h : S.surface.carrier ≃ₜ T.surface.carrier} (i : S.index)
    (hd : ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1, h (S.disc i z) = T.disc (σ i) z) : IsDiscHomeo σ h := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  refine ⟨homeomorphPreserves_of_preservesOrientationAt
    ((S.continuousOn_disc i).continuousAt (closedBall_mem_nhds 0 one_pos)) (S.preserves_disc i 0 h0)
    ((T.preserves_disc (σ i) 0 h0).congr ?_), hd⟩
  filter_upwards [isOpen_ball.mem_nhds h0] with z hz
  exact (hd i z (ball_subset_closedBall hz)).symm

/-- **A gluing followed by a homeomorphism of the glued surface** which respects the discs and the
Lagrangian subspaces is a gluing. -/
theorem exists_gluing_comp {a b : S.index} (G : Gluing S a b T) {σ : T.index ≃ T'.index}
    {h : T.surface.carrier ≃ₜ T'.surface.carrier} (hh : IsDiscHomeo σ h)
    (hl : T'.lagrangian = T.lagrangian.map (singularCohomologyB.map ℝ ℝ 1
      (h.symm : C(T'.surface.carrier, T.surface.carrier)))) :
    ∃ G' : Gluing S a b T', (∀ x, G'.toFun x = h (G.toFun x)) ∧
      ∀ j, G'.keep j = G.keep (σ.symm j) :=
  ⟨{ ne := G.ne
     keep := fun j => G.keep (σ.symm j)
     injective_keep := G.injective_keep.comp σ.symm.injective
     range_keep := (σ.symm.surjective.range_comp G.keep).trans G.range_keep
     toFun := fun x => h (G.toFun x)
     continuousOn_toFun := h.continuous.comp_continuousOn G.continuousOn_toFun
     image_body := by
       rw [← image_body_of_isDiscHomeo hh, ← G.image_body, image_image]
     toFun_eq_iff := fun x hx y hy => h.injective.eq_iff.trans (G.toFun_eq_iff x hx y hy)
     toFun_disc := fun j w hw => by
       rw [G.toFun_disc _ w hw, hh.2 _ w (sphere_subset_closedBall hw), σ.apply_symm_apply]
     preserves := fun φ z hz hc hφ => (G.preserves φ z hz hc hφ).comp_homeomorph
       (ContinuousAt.comp (G.continuousOn_toFun.continuousAt (Filter.mem_of_superset
         ((isOpen_openBody S).mem_nhds hz)
         (compl_subset_compl.2 (iUnion_mono fun _ => image_mono ball_subset_closedBall)))) hc) hh.1
     collapse := G.collapse.comp (h.symm : C(T'.surface.carrier, T.surface.carrier))
     collapse_toFun := fun x hx =>
       (congrArg G.collapse (h.symm_apply_apply _)).trans (G.collapse_toFun x hx)
     collapse_disc := fun j z hz => by
       refine (congrArg G.collapse (h.symm_apply_eq.2 ?_)).trans (G.collapse_disc (σ.symm j) z hz)
       rw [hh.2 _ z hz, σ.apply_symm_apply]
     lagrangian_eq := by
       rw [singularCohomologyB.map_comp, Submodule.map_comp, ← G.lagrangian_eq]
       exact hl }, fun _ => rfl, fun _ => rfl⟩

/-- Two surfaces side by side, in the other order. -/
def swappedSplit (S T : ParametrizedSurface) : Union T S (FurtherNotions.surfaceSum S T) where
  homeo := (ClosedOrientedManifold.sumComm S.surface T.surface).toHomeomorph
  preserves := (preserves_iff_homeomorphPreserves _).1
    (ClosedOrientedManifold.preserves_sumComm S.surface T.surface)
  indexEquiv := _root_.Equiv.sumComm _ _
  disc_inl _ _ _ := rfl
  disc_inr _ _ _ := rfl
  lagrangian_eq := by
    have h := sumLagrangian_comap_sumComm S.lagrangian T.lagrangian
    refine ((congrArg (Submodule.map _) h.symm).trans
      (Submodule.map_comap_eq_of_surjective (fun a => ⟨singularCohomologyB.map ℝ ℝ 1
        ((ClosedOrientedManifold.sumComm S.surface T.surface).toHomeomorph.symm : C(_, _)) a, ?_⟩)
          _)).symm
    refine (map_map_singularCohomology _ _ a).trans ?_
    rw [show (((ClosedOrientedManifold.sumComm S.surface T.surface).toHomeomorph.symm :
        C(_, _)).comp ⟨ClosedOrientedManifold.sumComm S.surface T.surface, _⟩) =
          ContinuousMap.id _ from ContinuousMap.ext fun x =>
            (ClosedOrientedManifold.sumComm S.surface T.surface).toHomeomorph.symm_apply_apply x,
      singularCohomologyB.map_id, LinearMap.id_apply]

end StatementNotions.HoledTorus

end
