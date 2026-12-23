/-
The column of the pairing under the map of the fusion.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Decorate.Arc
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.Strands

/-!
# The column of the pairing in the fused ball

The column is read in the continued cubes of the two balls, so its axis goes to the line over
`3 / 4`, from below up to the pairing and from it upwards, and about the middle the map is the
affine map of the column.

## Main results

* `BordismPresentation.ModularFunctor.carries_column`: the coloured points.
* `BordismPresentation.ModularFunctor.eventually_column`: the map about the pairing.
-/

open scoped Manifold ContDiff Topology
open BordismB DGGPR DGGPR.Spanning RibbonGraphB Set Filter Function CategoryTheory MonoidalCategory

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of the axis are fibres. -/
theorem axisPoints_eq (a : C × Bool) (T : Set ℝ) :
    axisPoints a T = ⋃ t ∈ T,
      ribbonFibre ((1 / 2 : ℝ), (1 / 2 : ℝ), t) ((0 : ℝ), (0 : ℝ), outward a.2) a.1 := by
  ext z
  simp only [mem_iUnion₂, axisPoints, ribbonFibre, mem_ofPred_eq]
  constructor
  · rintro ⟨t, ht, x, hx, y, hy, w, rfl⟩
    refine ⟨t, ht, x, hx, y, hy, w / outward a.2, ?_⟩
    rcases a.2 with _ | _ <;> simp [outward, div_neg]
  · rintro ⟨t, ht, x, hx, y, hy, e, rfl⟩
    exact ⟨t, ht, x, hx, y, hy, e * outward a.2, by simp⟩

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (2 + 1)) W]
  [IsManifold (𝓡∂ (2 + 1)) ∞ W] {M : CGP.UnitBall.Model} {σ : FusionShape} {L : σ.Lens} {δ : ℝ}
  {χL χR χc : ℝ × ℝ × ℝ → W} {F : W → M.W.carrier}
  (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (hl : σ.left = 1 / 16)
  (hFl : ∀ x y : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1,
    F (χL (x, y, topShift δ t)) = faceChart M (σ.leftCube δ (x, y, t)))
  (hFr : ∀ x y : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1,
    F (χR (x, y, topShift δ t)) = M.σ (L.rightMap δ (cubeSpace (x, y, t))))
  (harc : ∀ z, ‖(arcPlace (1 / 4) z).1‖ < 1 / 4 → (arcPlace (1 / 4) z).2 ∈ Ioo (0 : ℝ) 2 →
    χc z = if (arcPlace (1 / 4) z).2 ≤ 1 then
        χL (1 / 2 - (arcPlace (1 / 4) z).1.im,
          3 / 4 + (arcPlace (1 / 4) z).1.re / 16, 1 + (arcPlace (1 / 4) z).2)
      else χR (1 / 2 - (arcPlace (1 / 4) z).1.im,
          1 / 4 - (arcPlace (1 / 4) z).1.re / 16, 3 - (arcPlace (1 / 4) z).2))

include hδ hδ' hl hFl harc in
omit [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (2 + 1)) W]
  [IsManifold (𝓡∂ (2 + 1)) ∞ W] in
/-- The first half of the arc is read in the cube of the left ball. -/
theorem apply_arc_left {z : ℝ × ℝ × ℝ} (hw : ‖(arcPlace (1 / 4) z).1‖ ≤ 1 / 60)
    (hu : (arcPlace (1 / 4) z).2 ∈ Ioc (0 : ℝ) 1) :
    F (χc z) = faceChart M (σ.leftAxis ((arcPlace (1 / 4) z).1, 1 + (arcPlace (1 / 4) z).2)) := by
  rw [harc z (hw.trans_lt (by norm_num)) ⟨hu.1, by linarith [hu.2]⟩, if_pos hu.2]
  obtain ⟨t, ht, e⟩ : ∃ t ∈ Ioc (0 : ℝ) 1, topShift δ t = 1 + (arcPlace (1 / 4) z).2 := by
    rcases hu.2.lt_or_eq with h | h
    · obtain ⟨t, ht, e⟩ := exists_topShift_eq hδ hδ'
        (⟨by linarith [hu.1], by linarith⟩ : 1 + (arcPlace (1 / 4) z).2 ∈ Ioo (0 : ℝ) 2)
      exact ⟨t, Ioo_subset_Ioc_self ht, e⟩
    · exact ⟨1, ⟨one_pos, le_rfl⟩, by rw [topShift_one hδ, h]; norm_num⟩
  have h := σ.leftCube_axis hδ hδ' hw (rfl : topShift δ t = topShift δ t)
  rw [← e, hFl _ _ t ht, ← h, hl, one_div_mul_eq_div]

include hδ hδ' hFr harc in
omit [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (2 + 1)) W]
  [IsManifold (𝓡∂ (2 + 1)) ∞ W] in
/-- The second half of the arc is read in the cube of the right ball. -/
theorem apply_arc_right {z : ℝ × ℝ × ℝ} {w : ℂ} (hz : ‖(arcPlace (1 / 4) z).1‖ < 1 / 4)
    (hu : (arcPlace (1 / 4) z).2 ∈ Ioo (1 : ℝ) 2)
    (hre : σ.bandWidth (strandHeight (3 - (arcPlace (1 / 4) z).2)) * w.re =
      -((arcPlace (1 / 4) z).1.re / 16)) (him : w.im = (arcPlace (1 / 4) z).1.im)
    (hb : |w.re| ≤ σ.bandHalf L.eps (strandHeight (3 - (arcPlace (1 / 4) z).2)))
    (hd : |w.im / 8| ≤ L.depth) (hn : ‖w‖ ≤ 1 / 60) :
    F (χc z) = faceChart M (σ.rightAxis (w, 3 - (arcPlace (1 / 4) z).2)) := by
  rw [harc z hz ⟨by linarith [hu.1], hu.2⟩, if_neg (not_le.2 hu.1)]
  obtain ⟨t, ht, e⟩ := exists_topShift_eq hδ hδ'
    (⟨by linarith [hu.2], by linarith [hu.1]⟩ : 3 - (arcPlace (1 / 4) z).2 ∈ Ioo (0 : ℝ) 2)
  have hp : bandParam (strandHeight (3 - (arcPlace (1 / 4) z).2)) ≤ 1 / 3 := by
    rw [bandParam_strandHeight]
    have h1 := strictMono_raiseHeight.monotone
      (show (5 / 8 : ℝ) ≤ 3 - (arcPlace (1 / 4) z).2 by linarith [hu.2])
    rw [raiseHeight_of_le (by norm_num : (5 / 8 : ℝ) ≤ 3 / 4)] at h1
    linarith
  have e' := hFr (1 / 2 - w.im) (1 / 4 + σ.bandWidth (strandHeight (3 - (arcPlace (1 / 4) z).2)) *
    w.re) t (Ioo_subset_Ioc_self ht)
  rw [L.rightMap_straight hδ (Ioo_subset_Ioc_self ht) e hp hb hd hn, e] at e'
  rw [him, hre, ← sub_eq_add_neg] at e'
  exact e'

/-- The heights of the first half of the axis in the cube of the left ball. -/
theorem image_leftArcHeight : leftArcHeight '' Ioc (-1) (1 / 3) = Ioc (5 / 4 : ℝ) (23 / 12) := by
  ext x
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
    constructor <;> simp only [leftArcHeight] <;> linarith
  · rintro ⟨h1, h2⟩
    exact ⟨2 * (x - 2) + 1 / 2, ⟨by linarith, by linarith⟩, by simp only [leftArcHeight]; ring⟩

/-- The heights of the second half of the axis in the cube of the right ball. -/
theorem image_rightArcHeight : rightArcHeight '' Ico (2 / 3) 2 = Ioc (5 / 4 : ℝ) (23 / 12) := by
  ext x
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
    constructor <;> simp only [rightArcHeight] <;> linarith
  · rintro ⟨h1, h2⟩
    exact ⟨1 / 2 - 2 * (x - 2), ⟨by linarith, by linarith⟩, by simp only [rightArcHeight]; ring⟩

variable (hc : ∀ z ∈ column, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χc z)

include hδ hδ' hl hFl harc hc in
omit [MonoidalCategory C] [RightRigidCategory C] in
/-- **The first half of the axis** goes to the line below the pairing. -/
theorem carries_arcLeft (X : C) :
    Carries F χc (faceChart M) (axisPoints (X, true) (Ioc (-1) (1 / 3)))
      (planeRibbon (lineCurve (3 / 4)) (seamHeight '' Ioc (5 / 4) (23 / 12)) 1 X).1 := by
  rw [axisPoints_eq, fst_planeRibbon_lineCurve _ _ one_ne_zero, biUnion_image,
    ← image_leftArcHeight, biUnion_image]
  have h := carries_fibres (j := F) (χ₀ := χc) (χ := faceChart M) (I := Ioc (-1 : ℝ) (1 / 3))
    (g₀ := columnCoord) (g := σ.arcLeft) X
    (fun t _ => axisCoord_line _ t contDiff_const contDiff_const one_pos one_ne_zero)
    (fun t _ => σ.axisCoord_arcLeft t)
    (fun t ht => by
      rw [columnCoord, straightCoord_zero]
      exact hc _ ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
        show id t ∈ Icc (-1 : ℝ) 2 from ⟨ht.1.le, le_trans ht.2 (by norm_num)⟩⟩)
    (fun t ht => by
      rw [FusionShape.arcLeft, straightCoord_zero]
      refine isLocalDiffeomorphAt_faceChart (M := M) (seamHeight_mem_Ioo ?_ ?_) <;>
        simp only [leftArcHeight] <;> linarith [ht.1, ht.2])
    (fun t ht => ?_)
  · simpa only [columnCoord, FusionShape.arcLeft, straightCoord_zero, id_eq, outward, if_true]
      using h
  · have h1 : IsOpen {p : ℂ × ℝ | ‖p.1‖ < 1 / 60 ∧ p.2 ∈ Ioo (-1 : ℝ) (1 / 2)} :=
      (isOpen_lt continuous_fst.norm continuous_const).inter (isOpen_Ioo.preimage continuous_snd)
    filter_upwards [h1.mem_nhds (show ‖(0 : ℂ)‖ < 1 / 60 ∧ t ∈ Ioo (-1 : ℝ) (1 / 2) from
      ⟨by simp, ht.1, lt_of_le_of_lt ht.2 (by norm_num)⟩)] with p ⟨hn, ht'⟩
    have hnorm : ‖(⟨p.1.re / 16, p.1.im / 16⟩ : ℂ)‖ ≤ 1 / 60 := by
      rw [show (⟨p.1.re / 16, p.1.im / 16⟩ : ℂ) = p.1 / 16 by
        apply Complex.ext <;> simp, norm_div, show ‖(16 : ℂ)‖ = 16 by simp]
      linarith [norm_nonneg p.1]
    have e := apply_arc_left (z := columnCoord p) hδ hδ' hl hFl harc
      (by rw [arcPlace_columnCoord]; exact hnorm)
      (by rw [arcPlace_columnCoord]; constructor <;> dsimp only <;> linarith [ht'.1, ht'.2])
    rw [arcPlace_columnCoord] at e
    refine e.trans (congrArg _ ?_)
    rw [show (1 : ℝ) + (1 + (p.2 - 1 / 2) / 2) = leftArcHeight p.2 by
      simp only [leftArcHeight]; ring]
    exact σ.leftAxis_arcLeft p.1 p.2

include hδ hδ' hFr harc hc in
omit [MonoidalCategory C] [RightRigidCategory C] in
/-- **The second half of the axis** goes to the line above the pairing. -/
theorem carries_arcRight (X : C) :
    Carries F χc (faceChart M) (axisPoints (X, false) (Ico (2 / 3) 2))
      (planeRibbon (lineCurve (3 / 4)) (strandHeight '' Ioc (5 / 4) (23 / 12)) (-1) X).1 := by
  rw [axisPoints_eq, fst_planeRibbon_lineCurve _ _ (neg_ne_zero.2 one_ne_zero), biUnion_image,
    ← image_rightArcHeight, biUnion_image]
  set J := Ico (2 / 3 : ℝ) 2
  have h := carries_fibres (j := F) (χ₀ := χc) (χ := faceChart M) (I := (fun t => -t) '' J)
    (g₀ := fun p => columnCoord (p.1, -p.2)) (g := fun p => σ.arcRight (p.1, -p.2))
    (v₀ := fun _ => ((0 : ℝ), (0 : ℝ), (-1 : ℝ))) (v := fun _ => ((0 : ℝ), (0 : ℝ), (-1 : ℝ))) X
    (by
      rintro _ ⟨t, -, rfl⟩
      simpa [columnCoord] using (axisCoord_line (1 / 2) t (α := fun _ => 1) (β := fun _ => 1)
        contDiff_const contDiff_const one_pos one_ne_zero).reverse)
    (by
      rintro _ ⟨t, -, rfl⟩
      simpa using (σ.axisCoord_arcRight t).reverse)
    (by
      rintro _ ⟨t, ht, rfl⟩
      rw [neg_neg, columnCoord, straightCoord_zero]
      exact hc _ ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
        show id t ∈ Icc (-1 : ℝ) 2 from ⟨le_trans (by norm_num) ht.1, ht.2.le⟩⟩)
    (by
      rintro _ ⟨t, ht, rfl⟩
      rw [neg_neg, FusionShape.arcRight, straightCoord_zero]
      refine isLocalDiffeomorphAt_faceChart (M := M) (strandHeight_mem_Ioo ?_ ?_) <;>
        simp only [rightArcHeight] <;> linarith [ht.1, ht.2])
    (by
      rintro _ ⟨t, ht, rfl⟩
      let w : ℂ × ℝ → ℂ := fun p =>
        ⟨-(p.1.re / (256 * σ.bandWidth (strandHeight (rightArcHeight p.2)))), p.1.im / 16⟩
      have hw : Continuous w := by
        have hden : Continuous fun p : ℂ × ℝ =>
            256 * σ.bandWidth (strandHeight (rightArcHeight p.2)) :=
          continuous_const.mul (σ.contDiff_bandWidth.continuous.comp
            (contDiff_strandHeight.continuous.comp
              (contDiff_rightArcHeight.continuous.comp continuous_snd)))
        exact Complex.equivRealProdCLM.symm.continuous.comp
          ((((Complex.continuous_re.comp continuous_fst).div hden fun p =>
            mul_ne_zero (by norm_num) (σ.bandWidth_pos _).ne').neg).prodMk
            ((Complex.continuous_im.comp continuous_fst).div_const 16))
      have ht0 : Tendsto (fun p : ℂ × ℝ => (w p, strandHeight (rightArcHeight p.2)))
          (𝓝 ((0 : ℂ), t)) (𝓝 ((0 : ℂ), strandHeight (rightArcHeight t))) :=
        (hw.prodMk (contDiff_strandHeight.continuous.comp
          (contDiff_rightArcHeight.continuous.comp continuous_snd))).tendsto' _ _
          (by refine Prod.ext ?_ rfl; apply Complex.ext <;> simp [w])
      have hflip : Tendsto (fun p : ℂ × ℝ => (p.1, -p.2)) (𝓝 ((0 : ℂ), -t)) (𝓝 ((0 : ℂ), t)) :=
        (continuous_fst.prodMk continuous_snd.neg).tendsto' _ _ (by simp)
      have h1 : IsOpen {p : ℂ × ℝ | ‖p.1‖ < 1 / 60 ∧ p.2 ∈ Ioo (1 / 2 : ℝ) (5 / 2)} :=
        (isOpen_lt continuous_fst.norm continuous_const).inter (isOpen_Ioo.preimage continuous_snd)
      filter_upwards [hflip.eventually (ht0.eventually (L.eventually_room _)),
        hflip.eventually (h1.mem_nhds (show ‖(0 : ℂ)‖ < 1 / 60 ∧ t ∈ Ioo (1 / 2 : ℝ) (5 / 2) from
          ⟨by simp, lt_of_lt_of_le (by norm_num) ht.1, ht.2.trans (by norm_num)⟩))]
        with p ⟨hu, hξ, hn⟩ ⟨hn', ht'⟩
      have hH : 3 - (1 + (-p.2 - 1 / 2) / 2) = rightArcHeight (-p.2) := by
        simp only [rightArcHeight]; ring
      have e := apply_arc_right (z := columnCoord (p.1, -p.2)) (w := w (p.1, -p.2)) hδ hδ' hFr harc
        (by
          rw [arcPlace_columnCoord, show (⟨p.1.re / 16, p.1.im / 16⟩ : ℂ) = p.1 / 16 by
            apply Complex.ext <;> simp, norm_div, show ‖(16 : ℂ)‖ = 16 by simp]
          linarith [norm_nonneg p.1, hn'])
        (by rw [arcPlace_columnCoord]; constructor <;> dsimp only <;> linarith [ht'.1, ht'.2])
        (by
          rw [arcPlace_columnCoord, hH]
          simp only [w]
          field_simp [(σ.bandWidth_pos (strandHeight (rightArcHeight (-p.2)))).ne']
          ring)
        (by rw [arcPlace_columnCoord])
        (by rw [arcPlace_columnCoord, hH]; exact hu.le) hξ.le hn.le
      rw [arcPlace_columnCoord, hH] at e
      exact e.trans (congrArg _ (σ.rightAxis_arcRight p.1 (-p.2))))
  simpa only [biUnion_image, neg_neg, columnCoord, FusionShape.arcRight, straightCoord_zero,
    id_eq, outward, Bool.false_eq_true, if_false] using h

include hδ hδ' hl hFl hFr harc hc in
omit [MonoidalCategory C] [RightRigidCategory C] in
/-- **The ribbons of the column.** -/
theorem carries_column (x₀ x₁ : C) :
    Carries F χc (faceChart M)
      (axisPoints (x₀, true) (Ioc (-1) (1 / 3)) ∪ axisPoints (x₁, false) (Ico (2 / 3) 2))
      ((planeRibbon (lineCurve (3 / 4)) (seamHeight '' Ioc (5 / 4) (23 / 12)) 1 x₀).1 ∪
        (planeRibbon (lineCurve (3 / 4)) (strandHeight '' Ioc (5 / 4) (23 / 12)) (-1) x₁).1) :=
  (carries_arcLeft hδ hδ' hl hFl harc hc x₀).union (carries_arcRight hδ hδ' hFr harc hc x₁)

variable (hr : σ.right = 1 / 16)

include hδ hδ' hl hr hFl hFr harc in
omit [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (2 + 1)) W]
  [IsManifold (𝓡∂ (2 + 1)) ∞ W] in
/-- **About the pairing** the map is the affine map of the column. -/
theorem eventually_column (s : unitSquare) :
    ∀ᶠ z in 𝓝 (RibbonDiagramB.square s), F (χc z) = faceChart M (σ.columnMap z) := by
  have hP : Continuous (arcPlace (1 / 4)) := by
    rw [show arcPlace (1 / 4) = fun z : ℝ × ℝ × ℝ =>
      (((⟨(z.2.1 - 1 / 2) / 16, -((z.1 - 1 / 2) / 16)⟩ : ℂ)), 1 + (z.2.2 - 1 / 2) / 2) from
        funext arcPlace_apply]
    exact (Complex.equivRealProdCLM.symm.continuous.comp
      (((continuous_snd.fst.sub continuous_const).div_const 16).prodMk
        (((continuous_fst.sub continuous_const).div_const 16).neg))).prodMk
      (continuous_const.add ((continuous_snd.snd.sub continuous_const).div_const 2))
  have h1 : IsOpen {z : ℝ × ℝ × ℝ | ‖(arcPlace (1 / 4) z).1‖ < 1 / 60 ∧
      |(arcPlace (1 / 4) z).1.im / 8| < L.depth ∧
        (arcPlace (1 / 4) z).2 ∈ Ioo (9 / 10 : ℝ) (11 / 10)} :=
    (isOpen_lt hP.fst.norm continuous_const).inter
      ((isOpen_lt ((Complex.continuous_im.comp hP.fst).div_const 8).abs continuous_const).inter
        (isOpen_Ioo.preimage hP.snd))
  obtain ⟨s, hs⟩ := s
  obtain ⟨⟨ha, ha'⟩, hb, hb'⟩ := hs
  refine eventually_of_mem (h1.mem_nhds ⟨?_, ?_, ?_⟩) fun z ⟨hn, hd, hu⟩ => ?_
  · rw [arcPlace_apply]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp only [RibbonDiagramB.square, sub_self, zero_div, neg_zero, abs_zero, add_zero]
    rw [abs_lt]
    constructor <;> linarith
  · rw [arcPlace_apply]
    simpa [RibbonDiagramB.square] using L.depth_pos
  · rw [arcPlace_apply]
    constructor <;> simp only [RibbonDiagramB.square] <;> linarith
  · by_cases h : (arcPlace (1 / 4) z).2 ≤ 1
    · rw [apply_arc_left hδ hδ' hl hFl harc hn.le ⟨by linarith [hu.1], h⟩,
        σ.leftAxis_arcPlace hl (by linarith [hu.1])]
    · have hbw := σ.bandWidth_arc hr hu.2.le
      have hw : ‖(⟨-(arcPlace (1 / 4) z).1.re, (arcPlace (1 / 4) z).1.im⟩ : ℂ)‖ =
          ‖(arcPlace (1 / 4) z).1‖ := by
        rw [Complex.norm_def, Complex.norm_def]
        simp [Complex.normSq_apply]
      rw [apply_arc_right hδ hδ' hFr harc
          (w := ⟨-(arcPlace (1 / 4) z).1.re, (arcPlace (1 / 4) z).1.im⟩) (hn.trans (by norm_num))
          ⟨lt_of_not_ge h, hu.2.trans (by norm_num)⟩ (by rw [hbw]; ring) rfl ?_ hd.le
          (hw.trans_le hn.le),
        σ.rightAxis_arcPlace hu.2.le]
      have hZ : strandHeight (3 - (arcPlace (1 / 4) z).2) ≤ 117 / 200 := by
        rw [strandHeight_of_ge (by linarith [hu.2])]
        linarith [hu.2]
      rw [show |-(arcPlace (1 / 4) z).1.re| = |(arcPlace (1 / 4) z).1.re| from abs_neg _,
        FusionShape.bandHalf, smoothStep_of_le (by norm_num) hZ,
        smoothStep_of_le (by norm_num) (hZ.trans (by norm_num))]
      linarith [(Complex.abs_re_le_norm _).trans hn.le]

include hδ hδ' hl hr hFl hFr harc hc in
omit [IsManifold (𝓡∂ (2 + 1)) ∞ W] in
/-- The map is regular at the pairing. -/
theorem regular_column (s : unitSquare) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ F (χc (RibbonDiagramB.square s)) := by
  obtain ⟨s, hs⟩ := s
  obtain ⟨⟨ha, ha'⟩, hb, hb'⟩ := hs
  refine regular_of_chart_map (h := σ.columnMap)
    (Eventually.of_forall fun _ => σ.contDiff_columnMap.contDiffAt)
    (σ.bijective_fderiv_columnMap _) (hc _ ?_) (isLocalDiffeomorphAt_faceChart (M := M) ?_)
    (eventually_column hδ hδ' hl hFl hFr harc hr ⟨s, ⟨ha, ha'⟩, hb, hb'⟩)
  · refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> simp only [RibbonDiagramB.square] <;> linarith
  · constructor <;> simp only [FusionShape.columnMap, RibbonDiagramB.square] <;> linarith

omit [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (2 + 1)) W]
  [IsManifold (𝓡∂ (2 + 1)) ∞ W] in
/-- The image of the square of the pairing. -/
theorem columnMap_square (s : unitSquare) :
    σ.columnMap (RibbonDiagramB.square s) = (1 / 2, 5 / 8 + s.1.1 / 4, (55 + s.1.2) / 96) := by
  simp only [FusionShape.columnMap, RibbonDiagramB.square]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring

end BordismPresentation.ModularFunctor

end
