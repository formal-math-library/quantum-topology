import Canon.Other.Proofs.Skein.SkeinModule
import Canon.Other.Proofs.Lemmas.Skein.SpaceWindow

/-!
# Windows in space as positive embeddings

The windows around round circles are positive embeddings, and an affine map that fixes the
vertical vector sends a local model to its image with vertical framing; so a round circle is a
trivial circle.
-/

noncomputable section

open Module
open scoped Manifold ContDiff

namespace Canon.Skein.Closure

lemma isPositiveEmbedding_window (a : ℝ) : IsPositiveEmbedding (standardOrientation 3) (window a) :=
  ⟨(windowLinear.toHomeomorph.trans (Homeomorph.addLeft (pt a 0 0))).isOpenEmbedding,
    (contDiff_const.add windowLinear.contDiff).contMDiff, finrank_euclideanSpace_fin,
    isPositiveFrame_affine _ _ det_windowLinear_pos _⟩

lemma localPiece_affine (c : EuclideanSpace ℝ (Fin 3))
    (L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)) (hL : L vertical = vertical)
    (S : Set (EuclideanSpace ℝ (Fin 3))) :
    localPiece (I := 𝓡 3) (fun p => c + L p) S =
      lift '' ((fun p => c + L p) '' (S ∩ modelBox)) := by
  rw [localPiece, Set.image_image lift]
  refine Set.image_congr fun p _ => ?_
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show differential (𝓡 3) (𝓡 3) (fun p => c + L p) p vertical = vertical
  rw [differential_eq_fderiv, (L.hasFDerivAt.const_add c).fderiv]
  exact hL

/-- A round circle is a trivial circle added to the empty link. -/
theorem isTrivialCircleExtension_circle (a δ : ℝ) :
    IsTrivialCircleExtension (standardOrientation 3) (FramedLink.emptyLink _ _) (circle a δ) := by
  have he : (FramedLink.emptyLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))).support = ∅ :=
    Set.iUnion_eq_empty.2 fun i => i.elim0
  refine ⟨window a, isPositiveEmbedding_window a, ?_, ?_⟩
  · rw [he, Set.image_empty]
    exact Set.empty_disjoint _
  · rw [he, Set.empty_union, IsVertical.support (L := circle a δ) fun _ _ => rfl,
      show localPiece (I := 𝓡 3) (window a) unknotModel = _ from
        localPiece_affine (pt a 0 0) windowLinear windowLinear_single unknotModel]
    exact congrArg (lift '' ·) (image_window_unknot a δ).symm

end Canon.Skein.Closure
