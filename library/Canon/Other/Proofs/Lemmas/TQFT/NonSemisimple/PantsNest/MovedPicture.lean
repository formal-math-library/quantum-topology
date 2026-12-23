import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.Picture
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.MovedBands

/-!
# The moved nestings in the drawing

The moved picture of a nesting, seen in the box, consists of curves in the plane of the drawing
that are framed to the left.

## Main definitions

* `Canon.RoundPants.viewedPicture`, with `Canon.RoundPants.viewedCurve`,
  `Canon.RoundPants.viewedField` and `Canon.RoundPants.viewedSpeed`.

## Main results

* `Canon.RoundPants.mem_ribbons_viewedPicture`;
* `Canon.RoundPants.viewed_plane`, `Canon.RoundPants.viewed_left`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon.RoundPants

open Skein (RibbonPicture RibbonPoint SpacePicture)
open Skein.RibbonExamples (framedPoint)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable (σ : Bool) (k l p : ℤ) (r : ℕ) [r.AtLeastTwo]

/-- A nesting moved and then seen in the box. -/
def viewedMove : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := boxView ∘ nestMove σ

theorem contDiff_viewedMove : ContDiff ℝ ∞ (viewedMove σ) :=
  contDiff_boxView.comp (nestMove σ).contMDiff.contDiff

/-- The picture of a moved nesting seen in the box. -/
def viewedPicture :
    SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) :=
  (nestPicture σ k l p r).map (viewedMove σ)

/-- The core of a band in the drawing. -/
def viewedCurve (q : NestBand) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  boxView (movedCurve σ k l p q t)

/-- The field of a band in the drawing. -/
def viewedField (q : NestBand) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ (viewedMove σ) (bandCurve σ k l p q t) (bandField σ k l p q t)

/-- The velocity of a band in the drawing. -/
def viewedSpeed (q : NestBand) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ (viewedMove σ) (bandCurve σ k l p q t) (bandSpeed σ k l p q t)

theorem hasDerivAt_viewedCurve (q : NestBand) (t : ℝ) :
    HasDerivAt (viewedCurve σ k l p q) (viewedSpeed σ k l p q t) t :=
  ((contDiff_viewedMove σ).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    ((contDiff_bandCurve σ k l p q).differentiable (by simp) t).hasDerivAt

theorem contDiff_viewedCurve (q : NestBand) : ContDiff ℝ ∞ (viewedCurve σ k l p q) :=
  (contDiff_viewedMove σ).comp (contDiff_bandCurve σ k l p q)

theorem contDiff_viewedField (q : NestBand) : ContDiff ℝ ∞ (viewedField σ k l p q) :=
  (((contDiff_viewedMove σ).fderiv_right (by simp)).comp
    (contDiff_bandCurve σ k l p q)).clm_apply (contDiff_bandField σ k l p q)

theorem viewedSpeed_one (q : NestBand) (t : ℝ) :
    viewedSpeed σ k l p q t 1 = -(50 / 69) * movedSpeed σ k l p q t 2 := by
  have hp : ∀ i : Fin 3, ∀ {γ : ℝ → E3} {v : E3}, HasDerivAt γ v t →
      HasDerivAt (fun u ↦ γ u i) (v i) t := fun i {γ v} h ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t h
  refine (hp 1 (hasDerivAt_viewedCurve σ k l p q t)).unique ?_
  exact ((((hp 2 (hasDerivAt_movedCurve σ k l p q t)).const_sub (38 / 25)).const_mul
    (50 / 69 : ℝ)).congr_deriv (by ring)).congr_of_eventuallyEq
      (.of_forall fun u ↦ by simp [viewedCurve, boxView])

theorem viewedCurve_one (q : NestBand) (t : ℝ) :
    viewedCurve σ k l p q t 1 = viewY (movedCurve σ k l p q t 2) := by
  simp [viewedCurve, boxView, viewY]

/-- The bands lie in the middle plane of a nesting. -/
theorem band_plane (q : NestBand) (t : ℝ) :
    bandCurve σ k l p q t 1 = 0 ∧ bandField σ k l p q t 1 = 0 ∧
      bandSpeed σ k l p q t 1 = 0 := by
  have hs : bandSpeed σ k l p q t 1 = 0 := by
    rcases q with ⟨b | b, j⟩ | m
    · simp [(bandSpeed_pants σ k l p j t).1, speed]
    · simp [(bandSpeed_pants σ k l p j t).2, speed]
    · obtain ⟨a, -, e⟩ := exists_bandSpeed_shell σ k l p m t
      simp [e, markDir]
  refine ⟨?_, ?_, hs⟩ <;> rcases q with ⟨b | b, j⟩ | m <;>
    simp [bandCurve, bandField, core, inner_shrink_eq, field, speed, planeFraming_planePoint,
      markVector, markDir]

/-- In the middle plane a band has its field to the left of its velocity. -/
theorem band_left {q : NestBand} {t : ℝ} (ht : t ∈ Icc (bandLo q) (bandHi q)) :
    0 < bandSpeed σ k l p q t 0 * bandField σ k l p q t 2 -
      bandSpeed σ k l p q t 2 * bandField σ k l p q t 0 := by
  have ht' := Icc_band_subset q ht
  have key : ∀ (δ : ℝ) (i : Fin 6), 0 < speed δ i t 0 * field δ i t 2 -
      speed δ i t 2 * field δ i t 0 := fun δ i ↦ by
    have hb := bandScale_pos i ht'
    have hne : 0 < speedX δ i t ^ 2 + speedZ i t ^ 2 := by
      rw [← norm_sq_planePoint]
      exact pow_pos (norm_pos_iff.2 (speed_ne_zero δ i t)) 2
    simp [field, speed, planeFraming_planePoint]
    nlinarith [mul_pos hb hne]
  rcases q with ⟨b | b, j⟩ | m
  · rw [(bandSpeed_pants σ k l p j t).1]
    exact key _ _
  · rw [(bandSpeed_pants σ k l p j t).2]
    have := key (innerOffset σ k l p) (arcAt j)
    simp [bandField] at this ⊢
    linarith
  · obtain ⟨a, ha, e⟩ := exists_bandSpeed_shell σ k l p m t
    obtain ⟨h1, -⟩ := shellRadius_mem (shellTime_mem (m := m) ht').1
    rw [e]
    have : 0 < a * shellRadius (shellTime m t) := mul_pos ha (by linarith)
    obtain rfl | rfl | rfl := fin_three m <;>
      simp [bandField, markDir, markVector, markSign] <;> linarith

/-- Seen in the box, a positive map that moves no point across the middle plane has at a point of
the plane a differential that keeps the plane, positively for the pair of the axis and the
height. -/
theorem fderiv_boxView_comp_plane {Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hΦ : Differentiable ℝ Φ) {v : EuclideanSpace ℝ (Fin 3)}
    (hdet : 0 < LinearMap.det (fderiv ℝ Φ v).toLinearMap)
    (hy : ∀ w, ∃ a, 0 < a ∧ Φ w 1 = a * w 1) (hv : v 1 = 0) :
    (∀ u : EuclideanSpace ℝ (Fin 3), u 1 = 0 → fderiv ℝ (boxView ∘ Φ) v u 2 = 0) ∧
    ∃ D, 0 < D ∧ ∀ u w : EuclideanSpace ℝ (Fin 3), u 1 = 0 → w 1 = 0 →
      fderiv ℝ (boxView ∘ Φ) v u 0 * fderiv ℝ (boxView ∘ Φ) v w 1 -
        fderiv ℝ (boxView ∘ Φ) v u 1 * fderiv ℝ (boxView ∘ Φ) v w 0 =
      D * (u 0 * w 2 - u 2 * w 0) := by
  set L := fderiv ℝ (boxView ∘ Φ) v
  have hd := ((contDiff_boxView.differentiable (by simp)).comp hΦ v).hasFDerivAt
  have hl : ∀ u, HasDerivAt (fun s : ℝ ↦ boxView (Φ (v + s • u)) 2) (L u 2) 0 := fun u ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hd.hasLineDerivAt u)
  have h2 : ∀ w, boxView (Φ w) 2 = -(10 * Φ w 1) := fun w ↦ by simp [boxView]
  have hplane : ∀ u : E3, u 1 = 0 → L u 2 = 0 := fun u hu ↦ by
    refine (hl u).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (.of_forall fun s ↦ ?_))
    obtain ⟨a, -, e⟩ := hy (v + s • u)
    simp [h2, e, hv, hu]
  refine ⟨hplane, ?_⟩
  set e : Fin 3 → E3 := fun i ↦ EuclideanSpace.single i 1
  -- across the plane the third coordinate falls
  have hdet : 0 < LinearMap.det L.toLinearMap := by
    show 0 < LinearMap.det (fderiv ℝ (boxView ∘ Φ) v).toLinearMap
    rw [fderiv_comp v (contDiff_boxView.differentiable (by simp) _) (hΦ v),
      ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_pos (det_fderiv_boxView_pos _) hdet
  have hw : L (e 1) 2 ≤ 0 := by
    have h0 : boxView (Φ v) 2 = 0 := by
      obtain ⟨a, -, he⟩ := hy v
      simp [h2, he, hv]
    refine le_of_tendsto ((hl (e 1)).tendsto_slope_zero_right) ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    obtain ⟨a, ha, he⟩ := hy (v + s • e 1)
    simp [h0, h2, he, hv, e]
    exact mul_nonneg (inv_nonneg.2 hs.le) (by positivity)
  have hlin : ∀ u : E3, u 1 = 0 → u = u 0 • e 0 + u 2 • e 2 := fun u hu ↦ by
    ext i
    fin_cases i <;> simp [e, hu]
  have h20 : L (e 0) 2 = 0 ∧ L (e 2) 2 = 0 :=
    ⟨hplane _ (by simp [e]), hplane _ (by simp [e])⟩
  have hexp : LinearMap.det L.toLinearMap =
      -L (e 1) 2 * (L (e 0) 0 * L (e 2) 1 - L (e 0) 1 * L (e 2) 0) := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
      Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, h20, e]
    ring
  refine ⟨L (e 0) 0 * L (e 2) 1 - L (e 0) 1 * L (e 2) 0, ?_, fun u w hu hw' ↦ ?_⟩
  · rw [hexp] at hdet
    exact pos_of_mul_pos_right hdet (neg_nonneg.2 hw)
  · conv_lhs => rw [hlin u hu, hlin w hw']
    simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring


/-- At a point of the middle plane the differential of a viewed move keeps the plane, positively
for the pair of the axis and the height. -/
theorem fderiv_viewedMove_plane {v : EuclideanSpace ℝ (Fin 3)} (hv : v 1 = 0) :
    (∀ u : EuclideanSpace ℝ (Fin 3), u 1 = 0 → fderiv ℝ (viewedMove σ) v u 2 = 0) ∧
    ∃ D, 0 < D ∧ ∀ u w : EuclideanSpace ℝ (Fin 3), u 1 = 0 → w 1 = 0 →
      fderiv ℝ (viewedMove σ) v u 0 * fderiv ℝ (viewedMove σ) v w 1 -
        fderiv ℝ (viewedMove σ) v u 1 * fderiv ℝ (viewedMove σ) v w 0 =
      D * (u 0 * w 2 - u 2 * w 0) := by
  refine fderiv_boxView_comp_plane ((nestMove σ).contMDiff.contDiff.differentiable (by simp)) ?_
    (fun w ↦ ?_) hv
  · have h := (preservesOrientation_self_iff_det_pos _ _).1
      (isOrientationPreserving_nestMove σ v)
    rwa [differential, mfderiv_eq_fderiv] at h
  · obtain ⟨a, ha, e, -⟩ := exists_pos_nestMove σ w
    exact ⟨a, ha, e⟩

/-- A band lies in the plane of the drawing with its field. -/
theorem viewed_plane (q : NestBand) (t : ℝ) :
    viewedCurve σ k l p q t 2 = 0 ∧ viewedField σ k l p q t 2 = 0 := by
  obtain ⟨h1, h2, -⟩ := band_plane σ k l p q t
  refine ⟨?_, (fderiv_viewedMove_plane σ h1).1 _ h2⟩
  obtain ⟨a, -, e, -⟩ := exists_pos_nestMove σ (bandCurve σ k l p q t)
  simp [viewedCurve, movedCurve, boxView, e, h1]

/-- In the drawing the field of a band is to the left of its velocity. -/
theorem viewed_left {q : NestBand} {t : ℝ} (ht : t ∈ Icc (bandLo q) (bandHi q)) :
    0 < viewedSpeed σ k l p q t 0 * viewedField σ k l p q t 1 -
      viewedSpeed σ k l p q t 1 * viewedField σ k l p q t 0 := by
  obtain ⟨h1, h2, h3⟩ := band_plane σ k l p q t
  obtain ⟨-, D, hD, e⟩ := fderiv_viewedMove_plane σ h1
  rw [viewedSpeed, viewedField, e _ _ h3 h2]
  exact mul_pos hD (band_left σ k l p ht)

/-- The ribbons of a moved nesting in the drawing are the points of its bands. -/
theorem mem_ribbons_viewedPicture {d : RibbonPoint (UnrolledWeightModule r) (𝓡 3) E3} :
    d ∈ (viewedPicture σ k l p r).ribbons ↔ ∃ q, bandDegree σ k l p q ≠ 0 ∧
      ∃ t ∈ Icc (bandLo q) (bandHi q), ∃ a : ℝ, 0 < a ∧
        d = (framedPoint (viewedCurve σ k l p q t) (viewedField σ k l p q t),
          framedPoint (viewedCurve σ k l p q t) (a • viewedSpeed σ k l p q t),
          bandColour σ k l p r q) := by
  have hT : ∀ x v : E3, tangentMap (𝓡 3) (𝓡 3) (viewedMove σ) (framedPoint x v) =
      framedPoint (viewedMove σ x) (fderiv ℝ (viewedMove σ) x v) := fun x v ↦ by
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show mfderiv (𝓡 3) (𝓡 3) (viewedMove σ) x v = _
    rw [mfderiv_eq_fderiv]
    rfl
  have key : ∀ q t a, ((tangentMap (𝓡 3) (𝓡 3) (viewedMove σ) (bandPoint σ k l p r q t a).framed,
      tangentMap (𝓡 3) (𝓡 3) (viewedMove σ) (bandPoint σ k l p r q t a).direction,
      (bandPoint σ k l p r q t a).colour) : RibbonPoint (UnrolledWeightModule r) (𝓡 3) E3) =
        (framedPoint (viewedCurve σ k l p q t) (viewedField σ k l p q t),
          framedPoint (viewedCurve σ k l p q t) (a • viewedSpeed σ k l p q t),
          bandColour σ k l p r q) := fun q t a ↦ by
    simp only [bandPoint, RibbonPoint.framed, RibbonPoint.direction, RibbonPoint.colour, hT,
      map_smul]
    rfl
  constructor
  · rintro ⟨d', hd', rfl⟩
    obtain ⟨q, hq, t, ht, a, ha, rfl⟩ := (mem_ribbons_nestPicture σ k l p r).1 hd'
    exact ⟨q, hq, t, ht, a, ha, key q t a⟩
  · rintro ⟨q, hq, t, ht, a, ha, rfl⟩
    exact ⟨_, (mem_ribbons_nestPicture σ k l p r).2 ⟨q, hq, t, ht, a, ha, rfl⟩, key q t a⟩

end Canon.RoundPants
