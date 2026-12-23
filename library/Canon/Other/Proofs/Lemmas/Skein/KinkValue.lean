import Canon.Other.Proofs.Skein.SkeinModule.Lift
import Canon.Other.Proofs.Skein.SkeinModule.Map
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.Skein.WindowEmbedding

/-!
# The class of the closed positive kink

The closed figure eight with its two smoothings is a Kauffman triple in space, so its class is
`-A³` times that of a trivial circle.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.Skein.Closure

/-- The identity of space is orientation preserving and an open embedding. -/
lemma isPositiveEmbedding_identity : IsPositiveEmbedding (standardOrientation 3) id :=
  ⟨Topology.IsOpenEmbedding.id, contDiff_id.contMDiff, finrank_euclideanSpace_fin,
    isPositiveFrame_id _⟩

/-- A vertical link that is `outer` off the cube and a model inside agrees with that model. -/
lemma agreesWith_identity {L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hv : IsVertical L) (ho : L.image \ modelBox = outer)
    (hi : L.image ∩ modelBox = S ∩ modelBox) : AgreesWith id (lift '' outer) S L := by
  refine ⟨?_, ?_⟩
  · rw [proj_image_lift, Set.image_id]
    exact Set.disjoint_sdiff_left
  · have hp : localPiece (I := 𝓡 3) id S = lift '' (S ∩ modelBox) := by
      simp only [localPiece, tangentMap_id]
      rfl
    rw [hv.support, hp, ← Set.image_union, ← ho, ← hi, Set.sdiff_union_inter]

/-- Two distant circles are one of them with a trivial circle added. -/
lemma isTrivialCircleExtension_distantCircles :
    IsTrivialCircleExtension (standardOrientation 3) (circle 9 (-(1 / 4))) twoRound := by
  refine ⟨window (-9), isPositiveEmbedding_window _, ?_, ?_⟩
  · rw [IsVertical.support (L := circle 9 (-(1 / 4))) fun _ _ => rfl, proj_image_lift,
      image_circle, Set.disjoint_left]
    rintro p ⟨-, hp⟩ ⟨q, hq, rfl⟩
    have := abs_lt.1 (hq 0)
    simp [window_eq] at hp
    nlinarith
  · rw [IsVertical.support (L := twoRound) fun _ _ => rfl,
      IsVertical.support (L := circle 9 (-(1 / 4))) fun _ _ => rfl,
      show localPiece (I := 𝓡 3) (window (-9)) unknotModel = _ from
        localPiece_affine (pt (-9) 0 0) windowLinear windowLinear_single unknotModel,
      show (fun p => pt (-9) 0 0 + windowLinear p) '' (unknotModel ∩ modelBox) = _ from
        image_window_unknot (-9) (1 / 4), image_twoRound, Set.image_union]

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The closed positive kink is `-A³` times the value of a circle times the empty link. -/
theorem mk_closedKink :
    SkeinModule.mk (standardOrientation 3) R A kink =
      ((A : R) ^ 3 * ((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) •
        SkeinModule.mk (standardOrientation 3) R A (FramedLink.emptyLink _ _) := by
  have htriple : IsKauffmanTriple (standardOrientation 3) kink twoCircles oneCircle :=
    ⟨id, _, isPositiveEmbedding_identity,
      agreesWith_identity isVertical_kink kink_image_diff_modelBox kink_image_inter_modelBox,
      agreesWith_identity isVertical_twoCircles twoCircles_image_diff_modelBox
        twoCircles_image_inter_modelBox,
      agreesWith_identity isVertical_oneCircle oneCircle_image_diff_modelBox
        oneCircle_image_inter_modelBox⟩
  rw [SkeinModule.mk_kauffmanTriple htriple,
    SkeinModule.mk_eq_mk_of_isIsotopic (.rel _ _ twoCircles_isotopyStep),
    SkeinModule.mk_eq_mk_of_isIsotopic (.rel _ _ oneCircle_isotopyStep),
    SkeinModule.mk_trivialCircleExtension isTrivialCircleExtension_distantCircles,
    SkeinModule.mk_trivialCircleExtension (isTrivialCircleExtension_circle 0 0),
    SkeinModule.mk_trivialCircleExtension (isTrivialCircleExtension_circle 9 (-(1 / 4))),
    smul_smul, smul_smul, smul_smul, ← add_smul]
  congr 1
  linear_combination ((↑A⁻¹ : R) * ((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) * A.mul_inv

end Canon.Skein.Closure

end
