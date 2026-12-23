import Canon.Other.Proofs.Skein.SkeinAlgebra
import Canon.Other.Proofs.Lemmas.Skein.PlanarTrivialCircle
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.PlaneSpin
import Canon.Other.Proofs.Lemmas.Skein.WritheForm.Form

/-!
# The thickened plane at `A = i`

The thickened plane lies in space, orientation preservingly, so the sum over directions of `i` to
the writhe gives a linear form on the skein algebra of the plane at `A = i`. A crossing in it
breaks the relation with `A` and `A⁻¹` exchanged.
-/

noncomputable section

open Module Complex
open scoped Manifold ContDiff

namespace Canon.Skein.WritheForm

open PlanarCircle (planeOrientation ballMap isPositiveEmbedding_ballMap contMDiff_ballMap)

/-- The product orientation of two lines is the standard orientation of the plane. -/
lemma planeOrientation_eq : planeOrientation = Torus.planeManifoldOrientation := by
  refine congrArg ManifoldOrientation.ofVectorSpace
    ((Orientation.eq_or_eq_neg _ _ (by simp)).resolve_right fun h => ?_)
  have h1 : IsPositiveFrame realOrientation fun _ => (1 : ℝ) := by
    unfold realOrientation
    rw [Basis.isPositiveFrame_orientation, Basis.det_reindex]
    simp [Basis.det_apply, Basis.toMatrix_apply]
  have hp := (isPositiveFrame_prodOrientation_iff realOrientation realOrientation
    (fun _ => (1 : ℝ)) fun _ => (1 : ℝ)).2 (.inl ⟨h1, h1⟩)
  rw [h] at hp
  refine (show IsPositiveFrame Torus.planeOrientation _ from ?_).not_neg hp
  unfold Torus.planeOrientation
  convert isPositiveFrame_orientation_self
    ((Basis.finTwoProd ℝ).reindex (finCongr (show 2 = finrank ℝ (ℝ × ℝ) by simp))) using 1
  funext i
  obtain ⟨s, rfl⟩ := (prodFrameEquiv ℝ ℝ).surjective i
  have hz : ∀ j : Fin (finrank ℝ ℝ), j.val = 0 := fun j => by
    have := j.isLt
    simp only [finrank_self] at this
    omega
  rw [prodFrame, Function.comp_apply, Equiv.symm_apply_apply, Basis.reindex_apply]
  rcases s with j | j
  · rw [show (finCongr _).symm (prodFrameEquiv ℝ ℝ (.inl j)) = (0 : Fin 2) from
      Fin.ext (by simp [prodFrameEquiv, hz j])]
    simp
  · rw [show (finCongr _).symm (prodFrameEquiv ℝ ℝ (.inr j)) = (1 : Fin 2) from
      Fin.ext (by simp [prodFrameEquiv, hz j])]
    simp

lemma isOrientationPreserving_spaceMap :
    IsOrientationPreserving (thickeningOrientation planeOrientation) (standardOrientation 3)
      PlaneSpin.spaceMap := by
  rw [planeOrientation_eq]
  exact PlaneSpin.isOrientationPreserving_spaceMap

/-- Some triple in the thickened plane does not satisfy, at `A = i`, the crossing relation with
`A` and `A⁻¹` exchanged. -/
theorem exists_plane_kauffmanTriple_ne_mirror :
    ∃ L LA LB, IsKauffmanTriple (thickeningOrientation planeOrientation) L LA LB ∧
      SkeinAlgebra.mk planeOrientation ℂ (Units.mk0 I I_ne_zero) L ≠
        (↑(Units.mk0 I I_ne_zero)⁻¹ : ℂ) •
            SkeinAlgebra.mk planeOrientation ℂ (Units.mk0 I I_ne_zero) LA +
          I • SkeinAlgebra.mk planeOrientation ℂ (Units.mk0 I I_ne_zero) LB := by
  have hφ := isPositiveEmbedding_ballMap
  have hd : ∀ p, Function.Injective (mfderiv (𝓡 3) PlanarCircle.planeModel ballMap p) :=
    fun p => (hφ.bijective_mfderiv p).injective
  have agree : ∀ {L : FramedLink (𝓡 3) FrameParity.E3} {S}, Closure.IsVertical L →
      L.image \ modelBox = Closure.outer → L.image ∩ modelBox = S ∩ modelBox →
      AgreesWith (ballMap ∘ id)
        (tangentMap (𝓡 3) PlanarCircle.planeModel ballMap '' (Closure.lift '' Closure.outer) ∪ ∅) S
        (L.map contMDiff_ballMap hφ.1.injective hd) := fun {L S} hv ho hi => by
    refine AgreesWith.map_union (f := ballMap) (φ := id) (K := Closure.lift '' Closure.outer)
      (L := L) ⟨?_, ?_⟩ contMDiff_id contMDiff_ballMap hφ.1.injective (by simp)
      (by rw [FramedLink.support_map, Set.union_empty])
    · rw [Closure.proj_image_lift, Set.image_id]
      exact Set.disjoint_sdiff_left
    · rw [hv.support, show localPiece (I := 𝓡 3) id S = Closure.lift '' (S ∩ modelBox) by
        simp only [localPiece, tangentMap_id]; rfl, ← Set.image_union, ← ho, ← hi,
        Set.sdiff_union_inter]
  have hT : IsKauffmanTriple (thickeningOrientation planeOrientation)
      (Closure.kink.map contMDiff_ballMap hφ.1.injective hd)
      (Closure.twoCircles.map contMDiff_ballMap hφ.1.injective hd)
      (Closure.oneCircle.map contMDiff_ballMap hφ.1.injective hd) :=
    ⟨ballMap, _, hφ, agree Closure.isVertical_kink Closure.kink_image_diff_modelBox
        Closure.kink_image_inter_modelBox,
      agree Closure.isVertical_twoCircles Closure.twoCircles_image_diff_modelBox
        Closure.twoCircles_image_inter_modelBox,
      agree Closure.isVertical_oneCircle Closure.oneCircle_image_diff_modelBox
        Closure.oneCircle_image_inter_modelBox⟩
  refine ⟨_, _, _, hT, fun h => ?_⟩
  let F : SkeinModule (thickeningOrientation planeOrientation) ℂ (Units.mk0 I I_ne_zero) →ₗ[ℂ] ℂ :=
    writheLinearForm sq_unit_I ∘ₗ SkeinModule.map ℂ _ PlaneSpin.contMDiff_spaceMap
      PlaneSpin.spaceMap_injective isOrientationPreserving_spaceMap
  have h' := congrArg F h
  simp only [SkeinAlgebra.mk, inv_unit_I] at h'
  erw [map_add, map_smul, map_smul] at h'
  simp only [F, LinearMap.comp_apply, SkeinModule.map_mk, writheLinearForm_mk, smul_eq_mul] at h'
  exact writheSum_ne_of_kauffmanTriple (hT.map_union PlaneSpin.contMDiff_spaceMap
    PlaneSpin.spaceMap_injective isOrientationPreserving_spaceMap (C := ∅) (by simp)
    (by rw [FramedLink.support_map, Set.union_empty])
    (by rw [FramedLink.support_map, Set.union_empty])
    (by rw [FramedLink.support_map, Set.union_empty])) (show (2 : ℕ) ≠ 1 by decide) h'

end Canon.Skein.WritheForm
