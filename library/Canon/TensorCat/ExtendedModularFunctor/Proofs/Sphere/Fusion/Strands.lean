/-
Ribbons of the drawings as families of fibres.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.ColumnForms
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.Pieces
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.Transfer

/-!
# Strands

The coloured points of a ribbon in the plane of the row are a family of fibres, and the heights
of the two cubes continued through the handle are those of the stretched collar.

## Main results

* `BordismPresentation.ModularFunctor.fst_planeRibbon`, `fst_rowLines`.
* `BordismPresentation.ModularFunctor.exists_topShift_eq`, `image_topShift_Ico`.
-/

open scoped Manifold ContDiff Topology
open BordismB DGGPR DGGPR.Spanning RibbonGraphB Set Filter Function CategoryTheory

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C]

/-- The coloured points of a ribbon in the plane are fibres. -/
theorem fst_planeRibbon (γ : ℝ → ℝ × ℝ × ℝ) (I : Set ℝ) {s : ℝ} (hs : s ≠ 0) (X : C) :
    (planeRibbon γ I s X).1 = ⋃ t ∈ I, ribbonFibre (γ t) (s • deriv γ t) X := by
  ext z
  simp only [mem_iUnion₂, planeRibbon, ribbonFibre, mem_ofPred_eq]
  constructor
  · rintro ⟨t, ht, a, ha, b, hb, e, rfl⟩
    exact ⟨t, ht, a, ha, b, hb, e / s, by rw [smul_smul, smul_smul, div_mul_cancel₀ _ hs]⟩
  · rintro ⟨t, ht, a, ha, b, hb, e, rfl⟩
    exact ⟨t, ht, a, ha, b, hb, e * s, by rw [smul_smul, smul_smul]⟩

/-- The coloured points of a straight ribbon. -/
theorem fst_planeRibbon_lineCurve (y : ℝ) (I : Set ℝ) {s : ℝ} (hs : s ≠ 0) (X : C) :
    (planeRibbon (lineCurve y) I s X).1 =
      ⋃ t ∈ I, ribbonFibre ((1 / 2 : ℝ), y, t) ((0 : ℝ), (0 : ℝ), s) X := by
  simp [fst_planeRibbon _ _ hs, deriv_lineCurve, lineCurve]

/-- The coloured points of lines over a word. -/
theorem fst_rowLines (pos : ℕ → ℝ) (L : List C) (I : Set ℝ) :
    (rowLines pos L I).1 = ⋃ i : Fin L.length,
      ⋃ t ∈ I, ribbonFibre ((1 / 2 : ℝ), pos i + 1 / 2, t) ((0 : ℝ), (0 : ℝ), (1 : ℝ))
        (L.get i) := by
  simp only [rowLines_eq_iSup, Prod.fst_iSup, iSup_eq_iUnion,
    fst_planeRibbon_lineCurve _ _ one_ne_zero]

variable {δ : ℝ}

/-- The stretching fixes zero. -/
theorem topShift_zero (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) : topShift δ 0 = 0 :=
  topShift_of_le hδ (by linarith)

/-- A height below `2` comes from a height below `1`. -/
theorem exists_topShift_eq (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) {H : ℝ} (hH : H ∈ Ioo (0 : ℝ) 2) :
    ∃ t ∈ Ioo (0 : ℝ) 1, topShift δ t = H := by
  obtain ⟨t, rfl⟩ := surjective_shiftUp (l := 1 - 3 * δ / 4) (w := δ / 2) H
  refine ⟨t, ⟨(strictMono_topShift hδ).lt_iff_lt.1 ?_, (strictMono_topShift hδ).lt_iff_lt.1 ?_⟩,
    rfl⟩
  · rw [topShift_zero hδ hδ']
    exact hH.1
  · rw [topShift_one hδ]
    exact hH.2

/-- The stretching of the heights of the lines. -/
theorem image_topShift_Ico (hδ : 0 < δ) {a : ℝ} (ha : a ≤ 1 - 3 * δ / 4) :
    topShift δ '' Ico a 1 = Ico a 2 := by
  have h : topShift δ '' Ico a 1 = Ico (topShift δ a) (topShift δ 1) :=
    (StrictMono.orderIsoOfSurjective _ (strictMono_topShift hδ)
      (surjective_shiftUp (l := 1 - 3 * δ / 4) (w := δ / 2))).image_Ico a 1
  rwa [topShift_one hδ, topShift_of_le hδ ha] at h

/-- Straight coordinates about a line through the stretched collar. -/
theorem axisCoord_topShift (hδ : 0 < δ) (y t : ℝ) :
    AxisCoord (straightCoord y (fun _ => 1) (fun _ => 1) (topShift δ)) t
      ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
  obtain ⟨d, hd, hd'⟩ :=
    exists_hasDerivAt_shiftUp (l := 1 - 3 * δ / 4) (show (0 : ℝ) < δ / 2 by positivity) t
  exact axisCoord_straightCoord contDiff_const contDiff_const contDiff_shiftUp one_pos one_ne_zero
    hd one_ne_zero (by simpa using hd')

/-- Straight coordinates about a line. -/
theorem axisCoord_line (y t : ℝ) {α β : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β)
    (ha : 0 < α t) (hb : β t ≠ 0) :
    AxisCoord (straightCoord y α β id) t ((0 : ℝ), (0 : ℝ), (1 : ℝ)) :=
  axisCoord_straightCoord hα hβ contDiff_id ha hb one_pos one_ne_zero
    (by simpa using hasDerivAt_id t)

/-- The lowered heights are in the cube. -/
theorem seamHeight_mem_Ioo {H : ℝ} (h : 0 < H) (h' : H < 2) :
    seamHeight H ∈ Ioo (0 : ℝ) 1 :=
  ⟨seamHeight_of_le (show (0 : ℝ) ≤ 223 / 400 by norm_num) ▸ strictMono_seamHeight h,
    (seamHeight_two ▸ strictMono_seamHeight h').trans (by norm_num)⟩

namespace FusionShape

/-- The coordinates of the strand of the left ball run upwards. -/
theorem axisCoord_leftAxis (σ : FusionShape) (H : ℝ) :
    AxisCoord σ.leftAxis H ((0 : ℝ), (0 : ℝ), (1 : ℝ)) :=
  axisCoord_straightCoord (σ.contDiff_leftFactor.div_const _)
    (σ.contDiff_leftFactor.mul σ.contDiff_axisWidth) contDiff_seamHeight
    (div_pos (lt_of_lt_of_le one_pos (σ.leftFactor_mem _).1) (by norm_num))
    (mul_ne_zero (lt_of_lt_of_le one_pos (σ.leftFactor_mem _).1).ne' (σ.axisWidth_pos _).ne')
    (deriv_seamHeight_pos H) one_ne_zero
    (by simpa using (contDiff_seamHeight.differentiable (by simp) H).hasDerivAt)

/-- The straight part of the turned strand runs downwards. -/
theorem axisCoord_rightAxis (σ : FusionShape) (H : ℝ) :
    AxisCoord σ.rightAxis H ((0 : ℝ), (0 : ℝ), (-1 : ℝ)) := by
  have hf := σ.contDiff_rightFactor.comp contDiff_strandHeight
  refine axisCoord_straightCoord (hf.div_const _) (contDiff_const.mul hf).neg
    contDiff_strandHeight (div_pos (lt_of_lt_of_le one_pos (σ.rightFactor_mem _).1) (by norm_num))
    (neg_ne_zero.2 (mul_ne_zero σ.wE_pos.ne'
      (lt_of_lt_of_le one_pos (σ.rightFactor_mem _).1).ne'))
    (neg_pos.2 (deriv_strandHeight_neg H)) (neg_ne_zero.2 one_ne_zero) ?_
  simpa using (contDiff_strandHeight.differentiable (by simp) H).hasDerivAt

/-- The straight part of the strand in its cube runs upwards. -/
theorem axisCoord_straightSource (σ : FusionShape) (H : ℝ) :
    AxisCoord σ.straightSource H ((0 : ℝ), (0 : ℝ), (1 : ℝ)) :=
  axisCoord_line _ H contDiff_const (σ.contDiff_bandWidth.comp contDiff_strandHeight) one_pos
    (σ.bandWidth_pos _).ne'

/-- The image of the turn runs upwards. -/
theorem axisCoord_turnTarget (σ : FusionShape) (Z : ℝ) :
    AxisCoord σ.turnTarget Z ((0 : ℝ), (0 : ℝ), (1 : ℝ)) :=
  axisCoord_line _ Z (σ.contDiff_rightFactor.div_const _)
    (contDiff_const.mul σ.contDiff_rightFactor)
    (div_pos (lt_of_lt_of_le one_pos (σ.rightFactor_mem _).1) (by norm_num))
    (mul_ne_zero σ.wE_pos.ne' (lt_of_lt_of_le one_pos (σ.rightFactor_mem _).1).ne')

end FusionShape

/-- The heights of the turned strand are in the cube. -/
theorem strandHeight_mem_Ioo {H : ℝ} (h : 5 / 8 ≤ H) (h' : H < 2) :
    strandHeight H ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨lt_trans (by norm_num) (strandHeight_two ▸ strictAnti_strandHeight h'), ?_⟩
  refine strictMono_bandParam.lt_iff_lt.1 ?_
  rw [bandParam_strandHeight, bandParam_of_ge (by norm_num)]
  linarith [strictMono_raiseHeight.monotone h,
    raiseHeight_of_le (show (5 / 8 : ℝ) ≤ 3 / 4 by norm_num)]

end BordismPresentation.ModularFunctor

end
