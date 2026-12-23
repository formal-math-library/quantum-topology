import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.PicturePushed
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.CylinderDrawing
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.UnitSlabs
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.UnitSpokes

/-!
# The drawing of pants with a ball in the right hole

Moved onto the nest, the pants with the shell and the ball show in one cube of the upper half of
space the zigzag, where the stretched cylinder of the sphere shows vertical strands; both go
straight on below and above it at the same places and agree outside it.

## Main results

* `Canon.RoundPants.exists_unit_drawing`
-/

noncomputable section

open Set Function Filter Canon.Manifold
open scoped Manifold ContDiff Topology

namespace Canon.RoundPants

open Skein (IsPositiveEmbedding IsDrawing IsStraightRow RibbonPicture SpacePicture closedBox
  columnBox)
open UnrolledWeightModule (unitEnds unitDiagram unitPlainDiagram)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable (l : ℤ) (r : ℕ) [r.AtLeastTwo]

/-- The drawing of the pants with the ball is their moved picture seen in the box. -/
theorem unitViewed_eq :
    unitViewed l r = (((unitPicture r l).map rightMove : SpacePicture
      (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))).map boxView) :=
  (RibbonPicture.map_map _ (rightMove.mdifferentiable (by simp))
    (contDiff_boxView.contMDiff.mdifferentiable (by simp))).symm

/-- In the moved pants the directions sit at the points of the ribbons. -/
theorem direction_proj_unit {d}
    (hd : d ∈ ((unitPicture r l).map rightMove : SpacePicture (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r))).ribbons) :
    d.direction.proj = d.framed.proj := by
  obtain ⟨d', hd', rfl⟩ := hd
  rcases (mem_ribbons_unitPicture l r).1 hd' with ⟨q, t, -, a, -, rfl⟩ | ⟨t, -, a, -, rfl⟩ <;> rfl

/-- Moved onto the nest, the pants with a ball in the right hole show in one cube of the upper half
the zigzag, the stretched cylinder vertical strands; they go straight on below and above it at the
same places and agree off it, their coupon inside it. -/
theorem exists_unit_drawing :
    ∃ (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (δ : ℝ)
      (x x' : Fin (unitEnds r l).length → ℝ)
      (P P' : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))),
    0 < δ ∧ IsPositiveEmbedding (standardOrientation 3) φ ∧ range φ ⊆ nestDomain.carrier ∧
      (∀ w ∈ closedBox, 0 < φ w 2) ∧
      (IsDrawing (P.restrict closedBox) (unitDiagram r l) ∧
        IsStraightRow P _ x (-(1 + δ)) (-1) ∧ IsStraightRow P _ x' 1 (1 + δ) ∧
        ((unitPicture r l).map rightMove : SpacePicture _ _).restrict
          (φ '' columnBox (-(1 + δ)) (1 + δ)) = P.map φ) ∧
      (IsDrawing (P'.restrict closedBox) (unitPlainDiagram r l) ∧
        IsStraightRow P' _ x (-(1 + δ)) (-1) ∧ IsStraightRow P' _ x' 1 (1 + δ) ∧
        (cylinderPicture r l).restrict (φ '' columnBox (-(1 + δ)) (1 + δ)) = P'.map φ) ∧
      ((unitPicture r l).map rightMove : SpacePicture _ _).restrict (φ '' closedBox)ᶜ =
        (cylinderPicture r l).restrict (φ '' closedBox)ᶜ ∧
      ∀ c ∈ ((unitPicture r l).map rightMove : SpacePicture (UnrolledWeightModule r)
          (CouponColour (UnrolledWeightModule r))).coupons, ∀ q, c.1 q ∈ φ '' closedBox := by
  obtain ⟨φ, hφ, hm, hz, hg⟩ := exists_box_chart (δ := 1 / 4000) (by norm_num)
  have hδ : (0 : ℝ) < 1 / 4000 := by norm_num
  have hsub : closedBox ⊆ columnBox (-(1 + 1 / 4000)) (1 + 1 / 4000) := fun z h ↦
    ⟨h 0, h 2, by linarith [(abs_le.1 (h 1)).1], by linarith [(abs_le.1 (h 1)).2]⟩
  have hcube : φ '' closedBox = boxView ⁻¹' closedBox := Subset.antisymm
    (image_subset_iff.2 fun w hw ↦ by
      show boxView (φ w) ∈ closedBox
      rw [show boxView (φ w) = w from (hg w (hsub hw)).self_of_nhds]
      exact hw)
    fun v hv ↦ ⟨boxView v, hv, bijective_boxView.1 (hg _ (hsub hv)).self_of_nhds⟩
  have hdiff : Differentiable ℝ φ := hφ.2.1.contDiff.differentiable (by simp)
  have hcoup : ∀ c ∈ ((unitPicture r l).map rightMove : SpacePicture (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r))).coupons, ∀ q, boxView (c.1 q) ∈ closedBox :=
    fun c hc q ↦ coupons_unit_subset_box l r (c := (boxView ∘ c.1, c.2))
      (by rw [unitViewed_eq]; exact ⟨c, hc, rfl⟩) q
  refine ⟨φ, 1 / 4000, rowPlace r (cylinderMarks l) headPlace (map_markTip_cylinder r l),
    rowPlace r (cylinderMarks l) (fun m ↦ footPlace (0, m)) (map_markTip_cylinder r l),
    (unitViewed l r).restrict (columnBox (-(1 + 1 / 4000)) (1 + 1 / 4000)),
    ((cylinderPicture r l).map boxView : SpacePicture (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r))).restrict (columnBox (-(1 + 1 / 4000))
        (1 + 1 / 4000)),
    hδ, hφ, hm, hz, ⟨?_, isStraightRow_unit_heads r l hδ le_rfl,
      isStraightRow_unit_feet r l hδ le_rfl, ?_⟩,
    ⟨isDrawing_cylinder r l hδ.le, isStraightRow_cylinder_heads r l hδ le_rfl,
      isStraightRow_cylinder_feet r l hδ le_rfl, cylinder_column_eq r l hdiff hg⟩, ?_, fun c hc q ↦
        ?_⟩
  · rw [RibbonPicture.restrict_restrict _ hsub]
    exact isDrawing_unitViewed l r
  · rw [unitViewed_eq]
    exact restrict_image_column_eq hdiff hg (fun _ hd ↦ direction_proj_unit l r hd)
      fun c hc _ q _ ↦ hsub (hcoup c hc q)
  · rw [hcube, ← preimage_compl]
    refine RibbonPicture.eq_of_map_eq (J := 𝓡 3) bijective_boxView.1.injOn (fun v _ ↦ ?_)
      (subset_univ _) (subset_univ _) (fun d hd ↦ direction_proj_unit l r hd.1)
      (fun d hd ↦ direction_proj_cylinder r l hd.1) ?_
    · rw [mfderiv_eq_fderiv]
      exact (LinearMap.equivOfDetNeZero _ (det_fderiv_boxView_pos v).ne').injective
    · rw [← RibbonPicture.restrict_map, ← RibbonPicture.restrict_map, ← unitViewed_eq]
      exact restrict_compl_box_unit_eq r l
  · rw [hcube]
    exact hcoup c hc q

end Canon.RoundPants

end
