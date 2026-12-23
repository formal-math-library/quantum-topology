/-
The drawing of the left ball under the map of the fusion.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.Strands

/-!
# The drawing of the left ball in the fused ball

In the cube of the left ball continued through the handle up to the height `2` the low part of
the drawing stays, the lines over the points which stay come down into the cube again and the
last line is lowered below the seam.

## Main results

* `BordismPresentation.ModularFunctor.carries_leftBall`: the coloured points.
* `BordismPresentation.ModularFunctor.apply_lowPlaque`: the coupons.
-/

open scoped Manifold ContDiff Topology
open BordismB DGGPR DGGPR.Spanning RibbonGraphB Set Filter Function CategoryTheory MonoidalCategory

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

/-- The squashing near the plane of the row. -/
def squashLinear (c : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + squashFactor c p.2.1 * (p.1 - 1 / 2), p.2)

theorem contDiff_squashLinear (c : ℝ) : ContDiff ℝ ∞ (squashLinear c) :=
  (contDiff_const.add (((contDiff_squashFactor c).comp contDiff_snd.fst).mul
    (contDiff_fst.sub contDiff_const))).prodMk contDiff_snd

/-- In the plane of the row it scales across the plane. -/
theorem fderiv_squashLinear (c : ℝ) {p : ℝ × ℝ × ℝ} (hp : p.1 = 1 / 2) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ (squashLinear c) p v = (squashFactor c p.2.1 * v.1, v.2) := by
  have hs : HasFDerivAt (fun q : ℝ × ℝ × ℝ => squashFactor c q.2.1)
      (fderiv ℝ (fun q : ℝ × ℝ × ℝ => squashFactor c q.2.1) p) p :=
    ((((contDiff_squashFactor c).comp contDiff_snd.fst).differentiable (by simp)) p).hasFDerivAt
  have h : HasFDerivAt (squashLinear c) _ p :=
    ((hs.mul (hasFDerivAt_fst.sub_const (1 / 2))).const_add (1 / 2)).prodMk hasFDerivAt_snd
  rw [h.fderiv]
  simp [hp]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {W : Type}
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (2 + 1)) W] {M : CGP.UnitBall.Model}
  {σ : FusionShape} {δ : ℝ} {χ₀ : ℝ × ℝ × ℝ → W} {F : W → M.W.carrier} {A : List C} {q : C}
  (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4)
  (hF : ∀ x y : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1,
    F (χ₀ (x, y, topShift δ t)) = faceChart M (σ.leftCube δ (x, y, t)))

include hδ hδ' hF

omit [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (2 + 1)) W] in
/-- Up to the height `223 / 400` the map is the squashing. -/
theorem apply_low {p : ℝ × ℝ × ℝ} (hx : |p.1 - 1 / 2| ≤ 1)
    (hz : p.2.2 ∈ Ioc (0 : ℝ) (223 / 400)) :
    F (χ₀ p) = faceChart M (squashLinear (3 / 4) p) := by
  have h := hF p.1 p.2.1 p.2.2 ⟨hz.1, by linarith [hz.2]⟩
  rw [topShift_of_le hδ (by linarith [hz.2]), σ.leftCube_of_low hδ hδ' hz.2,
    squashMap_of_abs_le hx] at h
  exact h

omit [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (2 + 1)) W] in
/-- The coupons of the low part stay. -/
theorem apply_lowPlaque (u : 𝟙_ C ⟶ RibbonDiagramB.obj (leftRow A q))
    {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C} (hw : w ∈ (lowPart u).2) (s : unitSquare) :
    F (χ₀ (w.1 s)) = faceChart M (w.1 s) := by
  obtain ⟨hx, -, hz⟩ := (lowPart_mem u).2 w hw s
  rw [apply_low hδ hδ' hF (by simp [hx]) ⟨by linarith [hz.1], hz.2.le⟩]
  refine congrArg _ (Prod.ext ?_ rfl)
  simp [squashLinear, hx]

variable [IsManifold (𝓡∂ (2 + 1)) ∞ W]
  (hreg : ∀ p ∈ coneSlab, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ₀ p)

include hreg in
omit [IsManifold (𝓡∂ (2 + 1)) ∞ W] in
/-- The map is regular at the coupons of the low part. -/
theorem regular_lowPlaque (u : 𝟙_ C ⟶ RibbonDiagramB.obj (leftRow A q))
    {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C} (hw : w ∈ (lowPart u).2) (s : unitSquare) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ F (χ₀ (w.1 s)) := by
  obtain ⟨hx, -, hz⟩ := (lowPart_mem u).2 w hw s
  have hsq : 0 < squashFactor (3 / 4) (w.1 s).2.1 :=
    lt_of_lt_of_le (by norm_num) (squashFactor_mem _ _).1
  have hs : (w.1 s) ∈ coneSlab := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  refine regular_of_chart_map (h := squashLinear (3 / 4)) (χ := faceChart M)
    (Eventually.of_forall fun _ => (contDiff_squashLinear _).contDiffAt) ?_ (hreg _ hs)
    (isLocalDiffeomorphAt_faceChart (M := M) hs) ?_
  · refine Function.bijective_iff_has_inverse.2 ⟨fun v =>
      (v.1 / squashFactor (3 / 4) (w.1 s).2.1, v.2), fun v => ?_, fun v => ?_⟩ <;>
      rw [fderiv_squashLinear _ hx] <;> simp [hsq.ne', mul_div_cancel₀]
  · have h1 : IsOpen {p : ℝ × ℝ × ℝ | |p.1 - 1 / 2| < 1 ∧ p.2.2 ∈ Ioo (0 : ℝ) (223 / 400)} :=
      (isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).inter
        (isOpen_Ioo.preimage continuous_snd.snd)
    filter_upwards [h1.mem_nhds (show |(w.1 s).1 - 1 / 2| < 1 ∧
        (w.1 s).2.2 ∈ Ioo (0 : ℝ) (223 / 400) from
      ⟨by simp [hx], by linarith [hz.1], hz.2⟩)] with p hp
    exact apply_low hδ hδ' hF hp.1.le ⟨hp.2.1, hp.2.2.le⟩

include hreg in
omit [IsManifold (𝓡∂ (2 + 1)) ∞ W] in
/-- **The low part stays.** -/
theorem carries_lowPart (u : 𝟙_ C ⟶ RibbonDiagramB.obj (leftRow A q)) :
    Carries F χ₀ (faceChart M) (lowPart u).1 (lowPart u).1 := by
  have hmem := (lowPart_mem u).1
  have hsq : ∀ y, 0 < squashFactor (3 / 4) y := fun y =>
    lt_of_lt_of_le (by norm_num) (squashFactor_mem _ _).1
  have h := carries_map (j := F) (χ₀ := χ₀) (χ := faceChart M) (T := (lowPart u).1)
    (h := squashLinear (3 / 4)) (fun z hz => ?_) (fun z hz => hreg _ ?_)
    (fun z hz => isLocalDiffeomorphAt_faceChart (M := M) ?_) (fun z hz => ?_)
  · refine (congrArg (Carries F χ₀ (faceChart M) (lowPart u).1) ?_).mp h
    refine congrArg Prod.fst
      ((isPlanarFigure_lowPart u).map_eq_self (fun z hz => ?_) fun w hw s => ?_)
    · obtain ⟨hx, -, -⟩ := hmem z hz
      refine ⟨Prod.ext (by simp [squashLinear, hx]) rfl, fun a b => ?_, _, hsq z.1.2.1, ?_⟩ <;>
        simp [fderiv_squashLinear _ hx]
    · obtain ⟨hx, -, -⟩ := (lowPart_mem u).2 w hw s
      exact Prod.ext (by simp [squashLinear, hx]) rfl
  · obtain ⟨hx, -, -⟩ := hmem z hz
    refine ⟨Eventually.of_forall fun x => (contDiff_squashLinear _).contDiffAt, ?_⟩
    refine Function.bijective_iff_has_inverse.2 ⟨fun v =>
      (v.1 / squashFactor (3 / 4) z.1.2.1, v.2), fun v => ?_, fun v => ?_⟩ <;>
      rw [fderiv_squashLinear _ hx] <;>
      simp [(hsq z.1.2.1).ne', mul_div_cancel₀]
  · obtain ⟨-, -, hz'⟩ := hmem z hz
    exact ⟨by linarith [hz'.1], by linarith [hz'.2]⟩
  · obtain ⟨-, -, hz'⟩ := hmem z hz
    show (squashLinear (3 / 4) z.1).2.2 ∈ Ioo (0 : ℝ) 1
    exact ⟨show 0 < z.1.2.2 by linarith [hz'.1], show z.1.2.2 < 1 by linarith [hz'.2]⟩
  · obtain ⟨hx, -, hz'⟩ := hmem z hz
    have h1 : IsOpen {p : ℝ × ℝ × ℝ | |p.1 - 1 / 2| < 1 ∧ p.2.2 ∈ Ioo (0 : ℝ) (223 / 400)} :=
      (isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).inter
        (isOpen_Ioo.preimage continuous_snd.snd)
    filter_upwards [h1.mem_nhds (show |z.1.1 - 1 / 2| < 1 ∧ z.1.2.2 ∈ Ioo (0 : ℝ) (223 / 400) from
      ⟨by simp [hx], by linarith [hz'.1], hz'.2⟩)] with p hp
    exact apply_low hδ hδ' hF hp.1.le ⟨hp.2.1, hp.2.2.le⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- **A line off the ellipse** comes down into the cube. -/
theorem carries_leftLine {y : ℝ} (hy : 1 / 4 < |y - 3 / 4|)
    (hline : ∀ H ∈ Ioo (0 : ℝ) 2,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ₀ (1 / 2, y, H))
    (X : C) :
    Carries F χ₀ (faceChart M)
      (⋃ H ∈ Ico (223 / 400 : ℝ) 2,
        ribbonFibre ((1 / 2 : ℝ), y, H) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) X)
      (⋃ t ∈ Ico (223 / 400 : ℝ) 1,
        ribbonFibre ((1 / 2 : ℝ), y, t) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) X) := by
  rw [← image_topShift_Ico hδ (show (223 / 400 : ℝ) ≤ 1 - 3 * δ / 4 by linarith), biUnion_image]
  have hmem : ∀ t ∈ Ico (223 / 400 : ℝ) 1, topShift δ t ∈ Ioo (0 : ℝ) 2 := fun t ht => by
    refine ⟨by linarith [(le_shiftUp (l := 1 - 3 * δ / 4) (w := δ / 2) t).1, ht.1,
      show topShift δ t = shiftUp (1 - 3 * δ / 4) (δ / 2) t from rfl], ?_⟩
    exact topShift_one hδ ▸ strictMono_topShift hδ ht.2
  have h := carries_fibres (j := F) (χ₀ := χ₀) (χ := faceChart M) (I := Ico (223 / 400 : ℝ) 1)
    (g₀ := straightCoord y (fun _ => 1) (fun _ => 1) (topShift δ))
    (g := straightCoord y (fun _ => 1) (fun _ => 1) id) X
    (fun t _ => axisCoord_topShift hδ y t)
    (fun t _ => axisCoord_line y t contDiff_const contDiff_const one_pos one_ne_zero)
    (fun t ht => by rw [straightCoord_zero]; exact hline _ (hmem t ht))
    (fun t ht => by
      rw [straightCoord_zero]
      exact isLocalDiffeomorphAt_faceChart (M := M)
        ⟨by linarith [ht.1, id_eq t], by simpa using ht.2⟩)
    (fun t ht => ?_)
  · simpa only [straightCoord_zero, id_eq] using h
  · have h1 : IsOpen {p : ℂ × ℝ | 1 / 4 < |y + p.1.re - 3 / 4| ∧ p.2 ∈ Ioo (0 : ℝ) 1} :=
      (isOpen_lt continuous_const (((continuous_const.add
        (Complex.continuous_re.comp continuous_fst)).sub continuous_const).abs)).inter
        (isOpen_Ioo.preimage continuous_snd)
    filter_upwards [h1.mem_nhds (show 1 / 4 < |y + (0 : ℂ).re - 3 / 4| ∧ t ∈ Ioo (0 : ℝ) 1 from
      ⟨by simpa using hy, by linarith [ht.1], ht.2⟩)] with p hp
    have e := hF (1 / 2 - p.1.im) (y + p.1.re) p.2 ⟨hp.2.1, hp.2.2.le⟩
    rw [σ.leftCube_of_far hp.1.le] at e
    simpa [straightCoord] using e

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- **The last line** is lowered below the seam. -/
theorem carries_leftStrand
    (hline : ∀ H ∈ Ioo (0 : ℝ) 2,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ₀ (1 / 2, 3 / 4, H))
    (X : C) {a b : ℝ} (ha : 0 < a) (hb : b < 2) :
    Carries F χ₀ (faceChart M)
      (⋃ H ∈ Icc a b, ribbonFibre ((1 / 2 : ℝ), (3 / 4 : ℝ), H) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) X)
      (⋃ H ∈ Icc a b,
        ribbonFibre ((1 / 2 : ℝ), (3 / 4 : ℝ), seamHeight H) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) X) := by
  have h := carries_fibres (j := F) (χ₀ := χ₀) (χ := faceChart M) (I := Icc a b)
    (g₀ := straightCoord (3 / 4) (fun _ => 1) (fun _ => σ.left) id) (g := σ.leftAxis) X
    (fun t _ => axisCoord_line _ t contDiff_const contDiff_const one_pos σ.left_mem.1.ne')
    (fun t _ => σ.axisCoord_leftAxis t)
    (fun t ht => by
      rw [straightCoord_zero]
      exact hline _ ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hb⟩)
    (fun t ht => by
      rw [FusionShape.leftAxis, straightCoord_zero]
      exact isLocalDiffeomorphAt_faceChart (M := M)
        (seamHeight_mem_Ioo (lt_of_lt_of_le ha ht.1) (by linarith [ht.2])))
    (fun t ht => ?_)
  · simpa only [FusionShape.leftAxis, straightCoord_zero, id_eq] using h
  · have h1 : IsOpen {p : ℂ × ℝ | ‖p.1‖ < 1 / 60 ∧ p.2 ∈ Ioo (0 : ℝ) 2} :=
      (isOpen_lt continuous_fst.norm continuous_const).inter (isOpen_Ioo.preimage continuous_snd)
    filter_upwards [h1.mem_nhds (show ‖(0 : ℂ)‖ < 1 / 60 ∧ t ∈ Ioo (0 : ℝ) 2 from
      ⟨by simp, lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hb⟩)] with p ⟨hn, hH⟩
    obtain ⟨s, hs, e⟩ := exists_topShift_eq hδ hδ' hH
    have e' := hF (1 / 2 - p.1.im) (3 / 4 + σ.left * p.1.re) s (Ioo_subset_Ioc_self hs)
    rw [e, σ.leftCube_axis hδ hδ' hn.le e] at e'
    simpa [straightCoord] using e'

include hreg in
/-- **The drawing of the left ball** in the fused ball. -/
theorem carries_leftBall (u : 𝟙_ C ⟶ RibbonDiagramB.obj (leftRow A q))
    (hA : ∀ i < A.length, ∀ H ∈ Ioo (0 : ℝ) 2,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ₀ (1 / 2, frontPos i + 1 / 2, H))
    (hq : ∀ H ∈ Ioo (0 : ℝ) 2,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ₀ (1 / 2, 3 / 4, H)) :
    Carries F χ₀ (faceChart M)
      ((lowPart u).1 ∪ (rowLines frontPos A (Ico (223 / 400) 2)).1 ∪
        (planeRibbon (lineCurve (3 / 4)) (Icc (223 / 400) (5 / 4)) 1 q).1)
      ((lowPart u).1 ∪ (rowLines frontPos A (Ico (223 / 400) 1)).1 ∪
        (planeRibbon (lineCurve (3 / 4)) (seamHeight '' Icc (223 / 400) (5 / 4)) 1 q).1) := by
  simp only [fst_rowLines, fst_planeRibbon_lineCurve _ _ one_ne_zero, biUnion_image]
  refine ((carries_lowPart hδ hδ' hF hreg u).union (Carries.iUnion fun i => ?_)).union
    (carries_leftStrand hδ hδ' hF hq q (by norm_num) (by norm_num))
  refine carries_leftLine hδ hδ' hF ?_ (hA i i.2) _
  obtain ⟨h1, h2⟩ := frontPos_mem i
  exact lt_abs.2 (Or.inr (by linarith))

end BordismPresentation.ModularFunctor

end
