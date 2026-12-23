/-
The drawing of the right ball under the map of the fusion.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.Strands

/-!
# The drawing of the right ball in the fused ball

In the cube of the right ball continued through the handle up to the height `2` the high part of
the drawing and the lines over the points which stay are over the core and do not move, and the
turned strand is straightened to the line over `3 / 4`, running downwards.

## Main results

* `BordismPresentation.ModularFunctor.planeRibbon_bandCurve_straight`: the straight part.
* `BordismPresentation.ModularFunctor.carries_rightBall`: the coloured points.
* `BordismPresentation.ModularFunctor.apply_highPlaque`: the coupons.
-/

open scoped Manifold ContDiff Topology
open BordismB DGGPR DGGPR.Spanning RibbonGraphB Set Filter Function CategoryTheory MonoidalCategory

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C]

/-- The straight part of the turned strand is a line running upwards. -/
theorem planeRibbon_bandCurve_straight (X : C) :
    planeRibbon bandCurve (Ioc (37 / 64) (strandHeight (5 / 8))) (-1) X =
      planeRibbon (lineCurve (1 / 4)) (Ico (5 / 8) 1) 1 X := by
  have h0 : bandParam (strandHeight (5 / 8)) = -1 := by
    rw [bandParam_strandHeight, raiseHeight_of_le (by norm_num)]
    norm_num
  have h7 : bandParam (37 / 64) = -7 := by
    rw [bandParam_of_le (by norm_num)]
    norm_num
  have hle : ∀ Z ∈ Ioc (37 / 64 : ℝ) (strandHeight (5 / 8)),
      bandParam Z ∈ Ioc (-7 : ℝ) (-1) := fun Z hZ =>
    ⟨h7 ▸ strictMono_bandParam hZ.1, h0 ▸ strictMono_bandParam.monotone hZ.2⟩
  have himage : (fun Z => 1 / 2 + (1 - bandParam Z) / 16) '' Ioc (37 / 64) (strandHeight (5 / 8)) =
      Ico (5 / 8 : ℝ) 1 := by
    ext x
    constructor
    · rintro ⟨Z, hZ, rfl⟩
      obtain ⟨h1, h2⟩ := hle Z hZ
      constructor <;> dsimp only <;> linarith
    · rintro ⟨h1, h2⟩
      refine ⟨bandParamIso.symm (1 - 16 * (x - 1 / 2)), ⟨?_, ?_⟩, ?_⟩
      · refine strictMono_bandParam.lt_iff_lt.1 ?_
        rw [bandParam_bandParamIso_symm, h7]
        linarith
      · refine strictMono_bandParam.le_iff_le.1 ?_
        rw [bandParam_bandParamIso_symm, h0]
        linarith
      · simp only [bandParam_bandParamIso_symm]
        ring
  rw [← himage]
  refine planeRibbon_reparam _ X (fun Z hZ => ?_) fun Z hZ => ?_
  · have h : bandParam Z ≤ 1 / 3 := (hle Z hZ).2.trans (by norm_num)
    simp only [bandCurve, cupPath, lineCurve,
      smoothStep_of_le (show (1 / 3 : ℝ) < 2 / 3 by norm_num) h, arcHeight_of_le h, zero_div,
      add_zero]
  · have h : bandParam Z ≤ 1 / 3 := (hle Z hZ).2.trans (by norm_num)
    refine ⟨-(deriv bandParam Z / 16), neg_ne_zero.2 (div_ne_zero (deriv_bandParam_pos Z).ne'
        (by norm_num)), deriv bandParam Z / 16, div_pos (deriv_bandParam_pos Z) (by norm_num), ?_,
      by ring⟩
    rw [deriv_bandCurve, deriv_cupPath, deriv_smoothStep_of_le_third h, deriv_lineCurve,
      (hasDerivAt_arcHeight _).deriv, smoothStep_of_le (by norm_num) h,
      deriv_smoothStep_of_le_third h]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
    ring

/-- The turn is in the slab and below the height `3 / 4`. -/
theorem bandCurve_height {Z : ℝ} (hZ : Z ∈ Icc (strandHeight (5 / 8)) (29 / 48)) :
    (bandCurve Z).2.2 ∈ Ioo (0 : ℝ) (3 / 4) := by
  have h1 : -1 ≤ bandParam Z := by
    refine le_of_eq_of_le ?_ (strictMono_bandParam.monotone hZ.1)
    rw [bandParam_strandHeight, raiseHeight_of_le (by norm_num)]
    norm_num
  have h2 : bandParam Z ≤ 5 / 3 :=
    (strictMono_bandParam.monotone hZ.2).trans_eq (by rw [bandParam_of_ge (by norm_num)]; norm_num)
  have s0 := smoothStep_nonneg (1 / 3) (2 / 3) (bandParam Z)
  have s1 := smoothStep_le_one (1 / 3) (2 / 3) (bandParam Z)
  simp only [bandCurve, cupPath, arcHeight, mem_Ioo]
  constructor <;> nlinarith

variable [MonoidalCategory C] [RightRigidCategory C] {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) W] {M : CGP.UnitBall.Model} {σ : FusionShape}
  {L : σ.Lens} {δ : ℝ} {χ₀ : ℝ × ℝ × ℝ → W} {F : W → M.W.carrier} {p : C} {B : List C}
  (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4)
  (hF : ∀ x y : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1,
    F (χ₀ (x, y, topShift δ t)) = M.σ (L.rightMap δ (cubeSpace (x, y, t))))
  (hcore : 1 / 8 < σ.core * σ.wE)
  (hB : ∀ j < B.length, |wordPos (j + 1) - 1 / 4| < σ.core * σ.wE)

include hδ hδ' hF

omit [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (2 + 1)) W] [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C] in
/-- Near a point over the core in the upper part nothing moves. -/
theorem eventually_core {y z : ℝ} (hy : |y - 3 / 4| < σ.core * σ.wE)
    (hz : z ∈ Ioo (301 / 500 : ℝ) 1) :
    ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (1 / 2, y, z),
      F (χ₀ (q.1, q.2.1, topShift δ q.2.2)) = faceChart M q := by
  have h : IsOpen {q : ℝ × ℝ × ℝ | ‖σ.ell q‖ < σ.core ∧ |q.1 - 1 / 2| < L.depth ∧
      q.2.2 ∈ Ioo (301 / 500 : ℝ) 1} :=
    (isOpen_lt σ.continuous_ell.norm continuous_const).inter
      ((isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).inter
        (isOpen_Ioo.preimage continuous_snd.snd))
  refine eventually_of_mem (h.mem_nhds ⟨?_, by simpa using L.depth_pos, hz⟩) fun q hq => ?_
  · rw [show σ.ell (1 / 2, y, z) = (((y - 3 / 4) / σ.wE : ℝ) : ℂ) by
      apply Complex.ext <;> simp [FusionShape.ell], Complex.norm_real, Real.norm_eq_abs,
      abs_div, abs_of_pos σ.wE_pos, div_lt_iff₀ σ.wE_pos]
    exact hy
  · obtain ⟨he, hx, hz'⟩ := hq
    rw [hF q.1 q.2.1 q.2.2 ⟨by linarith [hz'.1], hz'.2.le⟩,
      L.rightMap_of_top hδ hδ' ⟨hz'.1.le, hz'.2.le⟩ he.le hx.le]
    rfl

include hcore hB

omit [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (2 + 1)) W] in
/-- Near the high part nothing moves. -/
theorem eventually_highPart (g : pᘁ ⟶ RibbonDiagramB.obj (wordRow B)) :
    (∀ z ∈ (highPart g).1, (∀ᶠ q in 𝓝 z.1, F (χ₀ q) = faceChart M q) ∧ z.1 ∈ coneSlab) ∧
      ∀ w ∈ (highPart g).2, ∀ s,
        (∀ᶠ q in 𝓝 (w.1 s), F (χ₀ q) = faceChart M q) ∧ w.1 s ∈ coneSlab := by
  set f := fun j : ℕ => |wordPos (j + 1) - 1 / 4|
  set S : Finset ℝ := insert (1 / 8) ((Finset.range B.length).image f) with hS
  have hne : S.Nonempty := ⟨_, Finset.mem_insert_self _ _⟩
  have hr : S.max' hne < σ.core * σ.wE := (Finset.max'_lt_iff _ hne).2 fun r hr => by
    rcases Finset.mem_insert.1 hr with rfl | hr
    · exact hcore
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hr
      exact hB j (Finset.mem_range.1 hj)
  have key : ∀ q : ℝ × ℝ × ℝ, q.1 = 1 / 2 → |q.2.1 - 3 / 4| ≤ S.max' hne →
      q.2.2 ∈ Icc (29 / 48 : ℝ) (5 / 8) →
      (∀ᶠ q' in 𝓝 q, F (χ₀ q') = faceChart M q') ∧ q ∈ coneSlab := fun q hx hy hz => by
    obtain ⟨x, y, z⟩ := q
    simp only at hx hy hz
    subst hx
    refine ⟨?_, by linarith [hz.1], by linarith [hz.2]⟩
    filter_upwards [eventually_core hδ hδ' hF (hy.trans_lt hr)
      (⟨by linarith [hz.1], by linarith [hz.2]⟩ : z ∈ Ioo (301 / 500 : ℝ) 1),
      (isOpen_lt continuous_snd.snd continuous_const).mem_nhds
        (show ((1 / 2 : ℝ), y, z).2.2 < 3 / 4 by show z < 3 / 4; linarith [hz.2])] with q' hq hlt
    rwa [topShift_of_le hδ (by linarith [show q'.2.2 < 3 / 4 from hlt])] at hq
  have hmem := highPart_mem g (r := S.max' hne) (Finset.le_max' _ _ (Finset.mem_insert_self _ _))
    fun j hj => Finset.le_max' _ _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem f (Finset.mem_range.2 hj)))
  exact ⟨fun z hz => (hmem.1 z hz).elim fun hx h => key _ hx h.1 h.2,
    fun w hw s => (hmem.2 w hw s).elim fun hx h => key _ hx h.1 h.2⟩

omit [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (2 + 1)) W] in
/-- The coupons of the high part stay. -/
theorem apply_highPlaque (g : pᘁ ⟶ RibbonDiagramB.obj (wordRow B))
    {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C} (hw : w ∈ (highPart g).2) (s : unitSquare) :
    F (χ₀ (w.1 s)) = faceChart M (w.1 s) :=
  ((eventually_highPart hδ hδ' hF hcore hB g).2 w hw s).1.self_of_nhds

omit hcore hB

variable [IsManifold (𝓡∂ (2 + 1)) ∞ W]
  (hreg : ∀ q ∈ coneSlab, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ₀ q)

include hcore hB hreg in
omit [IsManifold (𝓡∂ (2 + 1)) ∞ W] in
/-- The map is regular at the coupons of the high part. -/
theorem regular_highPlaque (g : pᘁ ⟶ RibbonDiagramB.obj (wordRow B))
    {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C} (hw : w ∈ (highPart g).2) (s : unitSquare) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ F (χ₀ (w.1 s)) := by
  obtain ⟨he, hs⟩ := (eventually_highPart hδ hδ' hF hcore hB g).2 w hw s
  exact regular_of_chart_map (h := id) (Eventually.of_forall fun _ => contDiffAt_id)
    (by rw [fderiv_id]; exact bijective_id) (hreg _ hs)
      (isLocalDiffeomorphAt_faceChart (M := M) hs) he

include hcore hB hreg in
omit [IsManifold (𝓡∂ (2 + 1)) ∞ W] in
/-- **The high part stays.** -/
theorem carries_highPart (g : pᘁ ⟶ RibbonDiagramB.obj (wordRow B)) :
    Carries F χ₀ (faceChart M) (highPart g).1 (highPart g).1 := by
  have hmem := (eventually_highPart hδ hδ' hF hcore hB g).1
  refine (congrArg (Carries F χ₀ (faceChart M) (highPart g).1) ?_).mp
    (carries_map (j := F) (χ₀ := χ₀) (χ := faceChart M) (T := (highPart g).1) (h := id)
      (fun z _ => ⟨Eventually.of_forall fun _ => contDiffAt_id,
        by rw [fderiv_id]; exact bijective_id⟩)
      (fun z hz => hreg _ (hmem z hz).2)
        (fun z hz => isLocalDiffeomorphAt_faceChart (M := M) (hmem z hz).2)
      fun z hz => (hmem z hz).1)
  exact (image_congr fun z _ => by simp [fderiv_id]).trans (image_id' _)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- **A line over the core** comes down into the cube. -/
theorem carries_rightLine {y : ℝ} (hy : |y - 3 / 4| < σ.core * σ.wE)
    (hline : ∀ H ∈ Ioo (0 : ℝ) 2,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ₀ (1 / 2, y, H))
    (X : C) :
    Carries F χ₀ (faceChart M)
      (⋃ H ∈ Ico (5 / 8 : ℝ) 2,
        ribbonFibre ((1 / 2 : ℝ), y, H) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) X)
      (⋃ t ∈ Ico (5 / 8 : ℝ) 1,
        ribbonFibre ((1 / 2 : ℝ), y, t) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) X) := by
  rw [← image_topShift_Ico hδ (show (5 / 8 : ℝ) ≤ 1 - 3 * δ / 4 by linarith), biUnion_image]
  have h := carries_fibres (j := F) (χ₀ := χ₀) (χ := faceChart M) (I := Ico (5 / 8 : ℝ) 1)
    (g₀ := straightCoord y (fun _ => 1) (fun _ => 1) (topShift δ))
    (g := straightCoord y (fun _ => 1) (fun _ => 1) id) X
    (fun t _ => axisCoord_topShift hδ y t)
    (fun t _ => axisCoord_line y t contDiff_const contDiff_const one_pos one_ne_zero)
    (fun t ht => by
      rw [straightCoord_zero]
      refine hline _ ⟨?_, topShift_one hδ ▸ strictMono_topShift hδ ht.2⟩
      exact lt_of_lt_of_le (show (0 : ℝ) < t by linarith [ht.1]) (le_shiftUp t).1)
    (fun t ht => by
      rw [straightCoord_zero]
      exact isLocalDiffeomorphAt_faceChart (M := M)
        ⟨show (0 : ℝ) < id t by linarith [ht.1, id_eq t], ht.2⟩)
    (fun t ht => ?_)
  · simpa only [straightCoord_zero, id_eq] using h
  · have hc := (contDiff_straightCoord (y₀ := y) (contDiff_const (c := (1 : ℝ)))
      (contDiff_const (c := (1 : ℝ))) contDiff_id).continuous.tendsto ((0 : ℂ), t)
    rw [straightCoord_zero] at hc
    filter_upwards [hc.eventually (eventually_core hδ hδ' hF hy
      (⟨by linarith [ht.1], ht.2⟩ : t ∈ Ioo (301 / 500 : ℝ) 1))] with q hq
    exact hq

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- **The straight part of the strand** is turned down about the line over `3 / 4`. -/
theorem carries_straight
    (hline : ∀ H ∈ Ioo (0 : ℝ) 2,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ₀ (1 / 2, 1 / 4, H))
    (X : C) {b : ℝ} (hb : b < 2) :
    Carries F χ₀ (faceChart M)
      (⋃ H ∈ Icc (5 / 8) b,
        ribbonFibre ((1 / 2 : ℝ), (1 / 4 : ℝ), H) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) X)
      (⋃ H ∈ Icc (5 / 8) b,
        ribbonFibre ((1 / 2 : ℝ), (3 / 4 : ℝ), strandHeight H) ((0 : ℝ), (0 : ℝ), (-1 : ℝ)) X) := by
  have hz : ∀ H ∈ Icc (5 / 8) b, H ∈ Ioo (0 : ℝ) 2 := fun H hH =>
    ⟨lt_of_lt_of_le (by norm_num) hH.1, hH.2.trans_lt hb⟩
  have h := carries_fibres (j := F) (χ₀ := χ₀) (χ := faceChart M) (I := Icc (5 / 8) b)
    (g₀ := σ.straightSource) (g := σ.rightAxis) X
    (fun t _ => σ.axisCoord_straightSource t) (fun t _ => σ.axisCoord_rightAxis t)
    (fun t ht => by
      rw [FusionShape.straightSource, straightCoord_zero]
      exact hline _ (hz t ht))
    (fun t ht => by
      rw [FusionShape.rightAxis, straightCoord_zero]
      exact isLocalDiffeomorphAt_faceChart (M := M) (strandHeight_mem_Ioo ht.1 (hz t ht).2))
    (fun t ht => ?_)
  · simpa only [FusionShape.straightSource, FusionShape.rightAxis, straightCoord_zero, id_eq]
      using h
  · have hp : bandParam (strandHeight t) < 1 / 3 := by
      rw [bandParam_strandHeight]
      have := (strictMono_raiseHeight.monotone ht.1)
      rw [raiseHeight_of_le (by norm_num : (5 / 8 : ℝ) ≤ 3 / 4)] at this
      linarith
    filter_upwards [L.eventually_straight (δ := δ) hδ hp,
      (isOpen_Ioo.preimage continuous_snd).mem_nhds
        (show ((0 : ℂ), t).2 ∈ Ioo (0 : ℝ) 2 from hz t ht)] with q hq hq2
    obtain ⟨s, hs, e⟩ := exists_topShift_eq hδ hδ' hq2
    have e' := hF (1 / 2 - q.1.im) (1 / 4 + σ.bandWidth (strandHeight q.2) * q.1.re) s
      (Ioo_subset_Ioc_self hs)
    rw [e, hq s (Ioo_subset_Ioc_self hs) e] at e'
    simp only [FusionShape.straightSource, straightCoord, id_eq, one_mul]
    exact e'

include hreg in
omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- **The turn** is straightened. -/
theorem carries_turn (X : C) :
    Carries F χ₀ (faceChart M)
      (⋃ Z ∈ Icc (strandHeight (5 / 8)) (29 / 48),
        ribbonFibre (bandCurve Z) ((-1 : ℝ) • deriv bandCurve Z) X)
      (⋃ Z ∈ Icc (strandHeight (5 / 8)) (29 / 48),
        ribbonFibre ((1 / 2 : ℝ), (3 / 4 : ℝ), Z) ((0 : ℝ), (0 : ℝ), (-1 : ℝ)) X) := by
  set J := Icc (strandHeight (5 / 8)) (29 / 48 : ℝ) with hJ
  have hcurve : ∀ Z, σ.turnCoord ((0 : ℂ), Z) = bandCurve Z := fun Z => by
    rw [bandCurve_eq_band σ]
    simp [FusionShape.turnCoord]
  have hderiv : ∀ Z, ((0 : ℝ), deriv (fun z => σ.band ((0 : ℝ), z)) Z) = deriv bandCurve Z := by
    intro Z
    rw [show bandCurve = fun z => ((1 / 2 : ℝ), σ.band ((0 : ℝ), z)) from
      funext (bandCurve_eq_band σ)]
    exact ((hasDerivAt_const Z (1 / 2 : ℝ)).prodMk (((σ.contDiff_band.comp
      (contDiff_const.prodMk contDiff_id)).differentiable (by simp) Z).hasDerivAt)).deriv.symm
  have hlow : ∀ Z ∈ J, strandHeight 2 < Z ∧ Z < 1 := fun Z hZ =>
    ⟨(strictAnti_strandHeight (by norm_num : (5 / 8 : ℝ) < 2)).trans_le hZ.1,
      hZ.2.trans_lt (by norm_num)⟩
  have h := carries_fibres (j := F) (χ₀ := χ₀) (χ := faceChart M)
    (I := (fun Z => -Z) '' J) (g₀ := fun q => σ.turnCoord (q.1, -q.2))
    (g := fun q => σ.turnTarget (q.1, -q.2))
    (v₀ := fun t => (-1 : ℝ) • deriv bandCurve (-t))
    (v := fun _ => ((0 : ℝ), (0 : ℝ), (-1 : ℝ))) X
    (by
      rintro _ ⟨Z, -, rfl⟩
      rw [neg_neg, neg_one_smul, ← hderiv]
      exact (σ.axisCoord_turnCoord Z).reverse)
    (by
      rintro _ ⟨Z, -, rfl⟩
      simpa using (σ.axisCoord_turnTarget Z).reverse)
    (by
      rintro _ ⟨Z, hZ, rfl⟩
      rw [neg_neg, hcurve]
      exact hreg _ (Ioo_subset_Ioo_right (by norm_num) (bandCurve_height hZ)))
    (by
      rintro _ ⟨Z, hZ, rfl⟩
      rw [neg_neg, FusionShape.turnTarget, straightCoord_zero]
      exact isLocalDiffeomorphAt_faceChart (M := M) ⟨by
        show 0 < id Z
        linarith [(hlow Z hZ).1, strandHeight_two, id_eq Z], (hlow Z hZ).2⟩)
    (by
      rintro _ ⟨Z, hZ, rfl⟩
      have hb : (σ.band ((0 : ℝ), Z)).2 ∈ Ioo (0 : ℝ) (3 / 4) := by
        have h := bandCurve_height hZ
        rwa [bandCurve_eq_band σ] at h
      have ht : Tendsto (fun q : ℂ × ℝ => (q.1, -q.2)) (𝓝 ((0 : ℂ), -Z)) (𝓝 ((0 : ℂ), Z)) :=
        (continuous_fst.prodMk continuous_snd.neg).tendsto' _ _ (by simp)
      have hzc : Continuous fun q : ℂ × ℝ => (σ.turnCoord q).2.2 :=
        σ.contDiff_turnCoord.continuous.snd.snd
      filter_upwards [ht.eventually (L.eventually_turn hδ hδ'
          ⟨strandHeight_two ▸ (hlow Z hZ).1, (hlow Z hZ).2⟩ hb),
        ht.eventually ((isOpen_Ioo.preimage hzc).mem_nhds
          (show (σ.turnCoord ((0 : ℂ), Z)).2.2 ∈ Ioo (0 : ℝ) (3 / 4) by
            rw [hcurve]
            exact bandCurve_height hZ))] with q hq hq2
      have e' := hF (σ.turnCoord (q.1, -q.2)).1 (σ.turnCoord (q.1, -q.2)).2.1
        (σ.turnCoord (q.1, -q.2)).2.2 ⟨hq2.1, le_trans hq2.2.le (by norm_num)⟩
      rw [topShift_of_le hδ (le_trans hq2.2.le (by linarith)), hq] at e'
      exact e')
  simpa only [biUnion_image, neg_neg, hcurve, FusionShape.turnTarget, straightCoord_zero, id_eq]
    using h

include hreg hcore hB in
/-- **The drawing of the right ball** in the fused ball. -/
theorem carries_rightBall (g : pᘁ ⟶ RibbonDiagramB.obj (wordRow B))
    (hBl : ∀ i < B.length, ∀ H ∈ Ioo (0 : ℝ) 2, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ)
      (𝓡∂ (2 + 1)) ∞ χ₀ (1 / 2, wordPos (i + 1) + 1 / 2, H))
    (hp : ∀ H ∈ Ioo (0 : ℝ) 2,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ₀ (1 / 2, 1 / 4, H)) :
    Carries F χ₀ (faceChart M)
      ((highPart g).1 ∪ (rowLines (fun i => wordPos (i + 1)) B (Ico (5 / 8) 2)).1 ∪
        (planeRibbon (lineCurve (1 / 4)) (Icc (5 / 8) (5 / 4)) 1 p).1 ∪
        (planeRibbon bandCurve (Icc (strandHeight (5 / 8)) (29 / 48)) (-1) p).1)
      ((highPart g).1 ∪ (rowLines (fun i => wordPos (i + 1)) B (Ico (5 / 8) 1)).1 ∪
        (planeRibbon (lineCurve (3 / 4)) (strandHeight '' Icc (5 / 8) (5 / 4)) (-1) p).1 ∪
        (planeRibbon (lineCurve (3 / 4)) (Icc (strandHeight (5 / 8)) (29 / 48)) (-1) p).1) := by
  simp only [fst_rowLines, fst_planeRibbon_lineCurve _ _ one_ne_zero,
    fst_planeRibbon_lineCurve _ _ (neg_ne_zero.2 one_ne_zero),
    fst_planeRibbon _ _ (neg_ne_zero.2 one_ne_zero), biUnion_image]
  refine (((carries_highPart hδ hδ' hF hcore hB hreg g).union (Carries.iUnion fun i => ?_)).union
    (carries_straight hδ hδ' hF hp p (by norm_num))).union (carries_turn hδ hδ' hF hreg p)
  refine carries_rightLine hδ hδ' hF ?_ (hBl i i.2) _
  rw [show wordPos ((i : ℕ) + 1) + 1 / 2 - 3 / 4 = wordPos ((i : ℕ) + 1) - 1 / 4 by ring]
  exact hB i i.2

end BordismPresentation.ModularFunctor

end
