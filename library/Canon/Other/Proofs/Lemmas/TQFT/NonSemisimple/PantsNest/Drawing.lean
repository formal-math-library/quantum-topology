import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Layered
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StepLayoutPicture
import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.PicturePushed
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.BoxChart
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.NestRows

/-!
# The drawing of the two nestings

Moved onto their common region, the two nestings of round pants show in one cube of the upper half
of space the two diagrams of nested pants, go straight on below and above it at the same places
and agree outside it.

## Main results

* `Canon.RoundPants.exists_nest_drawing`
-/

noncomputable section

open Set Function Filter Canon.Manifold
open scoped Manifold ContDiff Topology

namespace Canon.RoundPants

open Skein (IsPositiveEmbedding IsDrawing IsStraightRow RibbonPicture SpacePicture closedBox
  columnBox)
open UnrolledWeightModule (lineEnds degreeIndices highestWeightModule nestTop nestLeftDiagram
  nestRightDiagram)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable (σ : Bool) (k l p : ℤ) (r : ℕ) [r.AtLeastTwo]

/-- The picture in the drawing is the moved picture seen in the box. -/
theorem viewedPicture_eq :
    viewedPicture σ k l p r = (((nestPicture σ k l p r).map (nestMove σ) : SpacePicture
      (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))).map boxView) :=
  (RibbonPicture.map_map _ ((nestMove σ).mdifferentiable (by simp))
    (contDiff_boxView.contMDiff.mdifferentiable (by simp))).symm

/-- In a moved nesting the directions sit at the points of the ribbons. -/
theorem direction_proj_moved {d}
    (hd : d ∈ ((nestPicture σ k l p r).map (nestMove σ) : SpacePicture (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r))).ribbons) :
    d.direction.proj = d.framed.proj := by
  obtain ⟨d', hd', rfl⟩ := hd
  obtain ⟨q, -, t, -, a, -, rfl⟩ := (mem_ribbons_nestPicture σ k l p r).1 hd'
  rfl

/-- The points of the picture in the cube keep away from the four sides. -/
theorem bounds_box :
    ∀ z ∈ ((viewedPicture σ k l p r).restrict closedBox).points,
      |z 0| < 1 ∧ |z 1| ≤ 1 ∧ |z 2| < 1 := by
  rintro z (⟨d, ⟨hd, hbox⟩, rfl⟩ | hz)
  · refine ⟨?_, hbox 1, ?_⟩ <;>
      obtain ⟨q, -, t, ht, a, -, rfl⟩ := (mem_ribbons_viewedPicture σ k l p r).1 hd
    · exact (viewedCurve_eq_strandPoint ht (range_subset_box _
        ((viewedCurve_mem_closedBox σ k l p ht).1 hbox))).2.2
    · show |viewedCurve σ k l p q t 2| < 1
      rw [(viewed_plane σ k l p q t).1, abs_zero]
      exact one_pos
  · obtain ⟨c, hc, q, rfl⟩ := mem_iUnion₂.1 hz
    obtain ⟨⟨h1, -⟩, h2, -⟩ := q.2
    simp at h1 h2
    have hh : |holeCentre σ| = 2 := by cases σ <;> simp [holeCentre]
    obtain ⟨hh1, hh2⟩ := abs_le.1 hh.le
    refine ⟨?_, coupons_subset_box σ k l p r hc.1 q 1, ?_⟩ <;>
      rw [coupons_box] at hc <;> rcases hc with rfl | rfl <;>
      simp [Skein.flatCoupon, outerCorner, innerCorner] <;>
      rw [abs_lt] <;> constructor <;> linarith

/-- A nesting in the cube is a drawing of the word of its strands. -/
theorem isDrawing_box {s t : List (TangleEnd (UnrolledWeightModule r))}
    {d : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) s t}
    (h : Skein.IsWordPicture ((viewedPicture σ k l p r).restrict closedBox) d.slices s (-1) 1) :
    IsDrawing ((viewedPicture σ k l p r).restrict closedBox) d :=
  ⟨bounds_box σ k l p r, h, isOfArcs_viewedPicture σ k l p r⟩

variable {σ k l p r}

/-- A chart that inverts the view of the box near the column carries the picture in the column
back to the moved nesting. -/
theorem map_column_eq {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {δ : ℝ}
    (hδ : 0 ≤ δ) (hφ : Differentiable ℝ φ)
    (hg : ∀ w ∈ columnBox (-(1 + δ)) (1 + δ), boxView ∘ φ =ᶠ[𝓝 w] id) :
    ((nestPicture σ k l p r).map (nestMove σ) : SpacePicture (UnrolledWeightModule r)
        (CouponColour (UnrolledWeightModule r))).restrict (φ '' columnBox (-(1 + δ)) (1 + δ)) =
      ((viewedPicture σ k l p r).restrict (columnBox (-(1 + δ)) (1 + δ))).map φ := by
  rw [viewedPicture_eq]
  refine restrict_image_column_eq hφ hg (fun d ↦ direction_proj_moved σ k l p r)
    fun c hc _ q _ ↦ ?_
  have hb := coupons_subset_box σ k l p r (c := (boxView ∘ c.1, c.2)) (by
    rw [viewedPicture_eq]
    exact ⟨c, hc, rfl⟩) q
  exact ⟨hb 0, hb 2, by
    obtain ⟨h1, h2⟩ := abs_le.1 (hb 1)
    constructor <;> simp only [comp_apply] at h1 h2 ⊢ <;> linarith⟩

variable (k l p r)

/-- Moved onto the nest, the two nestings show in one cube of the upper half the two diagrams of
nested pants, go straight on below and above it at the same places and agree off it, their coupons
inside it. -/
theorem exists_nest_drawing :
    ∃ (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (δ : ℝ)
      (x : Fin ([(highestWeightModule r 0, false)] ++ lineEnds r (degreeIndices r [k + l + p]) ++
        [(highestWeightModule r 0, true)]).length → ℝ)
      (x' : Fin (nestTop r [(highestWeightModule r 0, false)] [(highestWeightModule r 0, true)]
        (highestWeightModule r 0, true) (highestWeightModule r 0, true) k l p).length → ℝ)
      (P P' : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))),
    0 < δ ∧ IsPositiveEmbedding (standardOrientation 3) φ ∧ range φ ⊆ nestDomain.carrier ∧
      (∀ w ∈ closedBox, 0 < φ w 2) ∧
      (IsDrawing (P.restrict closedBox)
          (nestLeftDiagram r [(highestWeightModule r 0, false)] [(highestWeightModule r 0, true)]
            (highestWeightModule r 0, true) (highestWeightModule r 0, true) k l p) ∧
        IsStraightRow P _ x (-(1 + δ)) (-1) ∧ IsStraightRow P _ x' 1 (1 + δ) ∧
        ((nestLeftPicture k l p r).map leftMove : SpacePicture _ _).restrict
          (φ '' columnBox (-(1 + δ)) (1 + δ)) = P.map φ) ∧
      (IsDrawing (P'.restrict closedBox)
          (nestRightDiagram r [(highestWeightModule r 0, false)] [(highestWeightModule r 0, true)]
            (highestWeightModule r 0, true) (highestWeightModule r 0, true) k l p) ∧
        IsStraightRow P' _ x (-(1 + δ)) (-1) ∧ IsStraightRow P' _ x' 1 (1 + δ) ∧
        ((nestRightPicture k l p r).map rightMove : SpacePicture _ _).restrict
          (φ '' columnBox (-(1 + δ)) (1 + δ)) = P'.map φ) ∧
      ((nestLeftPicture k l p r).map leftMove : SpacePicture _ _).restrict (φ '' closedBox)ᶜ =
        ((nestRightPicture k l p r).map rightMove : SpacePicture _ _).restrict (φ '' closedBox)ᶜ ∧
      ∀ c ∈ ((nestLeftPicture k l p r).map leftMove : SpacePicture (UnrolledWeightModule r)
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
  have hres : ∀ σ, ((viewedPicture σ k l p r).restrict
      (columnBox (-(1 + 1 / 4000)) (1 + 1 / 4000))).restrict closedBox =
        (viewedPicture σ k l p r).restrict closedBox := fun σ ↦
    RibbonPicture.restrict_restrict _ hsub
  refine ⟨φ, 1 / 4000, rowPlace r (headMarks k l p) headPlace (map_markTip_heads k l p r),
    rowPlace r (footMarks k l p) footPlace (map_markTip_feet k l p r),
    (viewedPicture true k l p r).restrict (columnBox (-(1 + 1 / 4000)) (1 + 1 / 4000)),
    (viewedPicture false k l p r).restrict (columnBox (-(1 + 1 / 4000)) (1 + 1 / 4000)),
    hδ, hφ, hm, hz, ⟨?_, isStraightRow_heads true k l p r hδ le_rfl,
      isStraightRow_feet true k l p r hδ le_rfl,
      map_column_eq (σ := true) (k := k) (l := l) (p := p) (r := r) hδ.le hdiff hg⟩,
    ⟨?_, isStraightRow_heads false k l p r hδ le_rfl,
      isStraightRow_feet false k l p r hδ le_rfl,
      map_column_eq (σ := false) (k := k) (l := l) (p := p) (r := r) hδ.le hdiff hg⟩, ?_,
    fun c hc q ↦ ?_⟩
  · rw [hres]
    exact isDrawing_box true k l p r (isWordPicture_nestLeft
      (isBranched_viewedPicture true k l p r) (coupons_box true k l p r))
  · rw [hres]
    exact isDrawing_box false k l p r (isWordPicture_nestRight
      (isBranched_viewedPicture false k l p r) (coupons_box false k l p r))
  · rw [hcube, ← preimage_compl]
    refine RibbonPicture.eq_of_map_eq (J := 𝓡 3) bijective_boxView.1.injOn (fun v _ ↦ ?_)
      (subset_univ _) (subset_univ _) (fun d hd ↦ direction_proj_moved true k l p r hd.1)
      (fun d hd ↦ direction_proj_moved false k l p r hd.1) ?_
    · rw [mfderiv_eq_fderiv]
      exact (LinearMap.equivOfDetNeZero _ (det_fderiv_boxView_pos v).ne').injective
    · rw [← RibbonPicture.restrict_map, ← RibbonPicture.restrict_map]
      exact (congrArg (·.restrict closedBoxᶜ) (viewedPicture_eq true k l p r).symm).trans
        ((restrict_compl_box_eq r true false).trans
          (congrArg (·.restrict closedBoxᶜ) (viewedPicture_eq false k l p r)))
  · rw [hcube]
    exact coupons_subset_box true k l p r (c := (boxView ∘ c.1, c.2))
      (by rw [viewedPicture_eq]; exact ⟨c, hc, rfl⟩) q

end Canon.RoundPants
