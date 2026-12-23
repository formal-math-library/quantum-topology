/-
A chart of the three-sphere about the picture of the S-move.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.RibbonGraph.DiagramMap
import Canon.Lemmas.RibbonGraph.SpaceFrame
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.Circles
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.Height

/-!
# The chart of the picture

The slab `0 < z < 1` is carried onto the sphere without a line through the two centres of the
solid tori: the third coordinate is the height of the picture, and the first two are, after a
turn about the second axis depending on the height and on the latitude, the stereographic
coordinates of the direction from the centre of the first solid torus, shrunk by `arsinh`.

## Main definitions

* `BordismPresentation.ModularFunctor.pictureLift`, `pictureTurn`, `pictureSlab`: the three steps
  from space to the slab.
* `BordismPresentation.ModularFunctor.slabCoord`: the coordinates of a point of the sphere.
* `BordismPresentation.ModularFunctor.pictureChart`: the chart.

## Main results

* `BordismPresentation.ModularFunctor.contMDiffOn_pictureChart`, `injOn_pictureChart`,
  `preservesAt_pictureChart`: it is a positive chart.
* `BordismPresentation.ModularFunctor.slabCoord_pictureChart`, `pictureChart_slabCoord`: the
  coordinates invert it.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter RibbonGraphB
open Metric (sphere)
open DGGPR (sqRadius)
open DGGPR.Spanning (coneSlab sqRadius_smul contDiff_sqRadius)

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The point at the height as logarithm of the distance, in the same direction. -/
def pictureLift (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (Real.exp (pictureHeight v) / √(sqRadius v)) • v

/-- The switch of the turn at the front of the latitudes. -/
def frontSwitch (a : ℝ) : ℝ :=
  smoothStep (9 / 10) (97 / 100) a

/-- The step of the turn with the motion of the second ball. -/
def topStep (h : ℝ) : ℝ :=
  smoothStep (27 / 20 - (53 / 400) ^ 2 / 20) (27 / 20 - (131 / 1000) ^ 2 / 20) h

/-- The angle of the turn at the height `h` and the latitude `a`: the back is turned first, at
the crossings the rest in place of it, then the back again; the front follows the second ball at
the top. -/
def pictureAngle (h a : ℝ) : ℝ :=
  Real.pi / 2 * (crossingStep h + crossingSwitch a *
    (smoothStep (-(17 / 250)) (-(51 / 1000)) h - 2 * crossingStep h +
      smoothStep (191 / 200) (39 / 40) h) - frontSwitch a * crossingStep h * (1 - topStep h))

/-- The turn about the second axis. -/
def turnAboutSecond (θ : ℝ) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (Real.cos θ * v.1 - Real.sin θ * v.2.2, v.2.1, Real.sin θ * v.1 + Real.cos θ * v.2.2)

/-- The latitude about the second axis. -/
def pictureLatitude (v : ℝ × ℝ × ℝ) : ℝ :=
  v.2.1 / √(sqRadius v)

/-- The turn of space. -/
def pictureTurn (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  turnAboutSecond (pictureAngle (logRadius v) (pictureLatitude v)) v

/-- The turn of space undone. -/
def pictureTurnBack (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  turnAboutSecond (-pictureAngle (logRadius v) (pictureLatitude v)) v

/-- The shrinking of the stereographic coordinates. -/
def slabShrink (r : ℝ) : ℝ :=
  Real.arsinh (10 * r) / (4 * Real.arsinh 10)

/-- The shrinking undone. -/
def slabGrow (u : ℝ) : ℝ :=
  Real.sinh (4 * Real.arsinh 10 * u) / 10

/-- The coordinates of the slab of a turned point: the stereographic coordinates of its direction
from the pole `(0, 1, 1) / √2`, shrunk, and the height. -/
def pictureSlab (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + slabShrink (v.1 / (√(sqRadius v) - (v.2.1 + v.2.2) / √2)),
    1 / 2 + slabShrink ((v.2.2 - v.2.1) / √2 / (√(sqRadius v) - (v.2.1 + v.2.2) / √2)),
    5 / 8 * (logRadius v + 1 / 4))

/-- The sum of the squares of the grown coordinates of the slab. -/
def slabSquares (q : ℝ × ℝ × ℝ) : ℝ :=
  slabGrow (q.1 - 1 / 2) ^ 2 + slabGrow (q.2.1 - 1 / 2) ^ 2

/-- The turned point with given coordinates in the slab. -/
def slabVector (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (Real.exp (8 / 5 * q.2.2 - 1 / 4) / (slabSquares q + 1)) •
    (2 * slabGrow (q.1 - 1 / 2), (slabSquares q - 1 - 2 * slabGrow (q.2.1 - 1 / 2)) / √2,
      (slabSquares q - 1 + 2 * slabGrow (q.2.1 - 1 / 2)) / √2)

/-- The coordinates of the slab of a point of the sphere. -/
def slabCoord (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℝ × ℝ × ℝ :=
  pictureSlab (pictureTurn (pictureLift (pictureCoords x)))

/-- The chart of the picture. -/
def pictureChart (q : ℝ × ℝ × ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  picturePoint (invFunOn pictureLift {0}ᶜ (pictureTurnBack (slabVector q)))

section Lift

theorem sqRadius_pictureLift {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) :
    sqRadius (pictureLift v) = Real.exp (pictureHeight v) ^ 2 := by
  have h := sqRadius_pos hv
  rw [pictureLift, sqRadius_smul, div_pow, Real.sq_sqrt h.le, div_mul_cancel₀ _ h.ne']

theorem logRadius_pictureLift {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) :
    logRadius (pictureLift v) = pictureHeight v := by
  rw [logRadius, sqRadius_pictureLift hv, Real.log_pow, Real.log_exp]
  push_cast
  ring

theorem pictureLift_ne_zero {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) : pictureLift v ≠ 0 :=
  smul_ne_zero (div_pos (Real.exp_pos _) (Real.sqrt_pos.2 (sqRadius_pos hv))).ne' hv

theorem contDiffAt_pictureLift {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) : ContDiffAt ℝ ∞ pictureLift v :=
  ((contDiffAt_pictureHeight hv).exp.div (contDiff_sqRadius.contDiffAt.sqrt (sqRadius_pos hv).ne')
    (Real.sqrt_pos.2 (sqRadius_pos hv)).ne').smul contDiffAt_id

/-- The determinant of a radial map. -/
theorem det3_radial (φ : ℝ) (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) (v : ℝ × ℝ × ℝ) :
    det3 (φ • (1, 0, 0) + L (1, 0, 0) • v) (φ • (0, 1, 0) + L (0, 1, 0) • v)
      (φ • (0, 0, 1) + L (0, 0, 1) • v) = φ ^ 2 * (φ + L v) := by
  have h : L v = v.1 * L (1, 0, 0) + v.2.1 * L (0, 1, 0) + v.2.2 * L (0, 0, 1) := by
    simp only [← smul_eq_mul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  rw [h]
  simp [det3]
  ring

theorem det3_fderiv_pictureLift {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) :
    0 < det3 (fderiv ℝ pictureLift v (1, 0, 0)) (fderiv ℝ pictureLift v (0, 1, 0))
      (fderiv ℝ pictureLift v (0, 0, 1)) := by
  have h := sqRadius_pos hv
  set φ : ℝ × ℝ × ℝ → ℝ := fun w => Real.exp (pictureHeight w) / √(sqRadius w) with hφ
  have hd : HasFDerivAt φ (fderiv ℝ φ v) v :=
    (((contDiffAt_pictureHeight hv).exp.div (contDiff_sqRadius.contDiffAt.sqrt h.ne')
      (Real.sqrt_pos.2 h).ne').differentiableAt (by simp)).hasFDerivAt
  have hlift : HasFDerivAt pictureLift (φ v • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) +
      (fderiv ℝ φ v).smulRight v) v := hd.smul (hasFDerivAt_id v)
  rw [hlift.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, id_eq,
    ContinuousLinearMap.coe_id']
  rw [det3_radial]
  have hpos : 0 < φ v := div_pos (Real.exp_pos _) (Real.sqrt_pos.2 h)
  refine mul_pos (pow_pos hpos 2) ?_
  obtain ⟨c, hc, hH⟩ := exists_hasDerivAt_pictureHeight_ray hv
  have h1 : HasDerivAt (fun t : ℝ => t * φ (t • v)) (φ v + fderiv ℝ φ v v) 1 := by
    have hray : HasDerivAt (fun t : ℝ => t • v) v 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const v
    have hcomp := HasFDerivAt.comp_hasDerivAt 1
      (show HasFDerivAt φ (fderiv ℝ φ v) ((1 : ℝ) • v) by rwa [one_smul]) hray
    exact (((hasDerivAt_id (1 : ℝ)).mul hcomp).congr_deriv (by simp)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => rfl)
  have h2 : HasDerivAt (fun t : ℝ => t * φ (t • v))
      (Real.exp (pictureHeight ((1 : ℝ) • v)) * c / √(sqRadius v)) 1 := by
    refine (hH.exp.div_const _).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds (zero_lt_one' ℝ)] with t ht
    simp only [hφ, sqRadius_smul, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
    field_simp
  rw [h1.unique h2]
  positivity

theorem smul_eq_self_of_pictureHeight_eq {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) {t : ℝ} (ht : 0 < t)
    (h : pictureHeight (t • v) = pictureHeight v) : t • v = v := by
  have := (strictMonoOn_pictureHeight_ray hv).injOn ht (show (0 : ℝ) < 1 from one_pos)
    (by simpa using h)
  rw [this, one_smul]

theorem injOn_pictureLift : InjOn pictureLift {0}ᶜ := by
  intro v hv w hw h
  have hH : pictureHeight v = pictureHeight w := by
    rw [← logRadius_pictureLift hv, ← logRadius_pictureLift hw, h]
  have ha : 0 < Real.exp (pictureHeight v) / √(sqRadius v) :=
    div_pos (Real.exp_pos _) (Real.sqrt_pos.2 (sqRadius_pos hv))
  have hb : 0 < Real.exp (pictureHeight w) / √(sqRadius w) :=
    div_pos (Real.exp_pos _) (Real.sqrt_pos.2 (sqRadius_pos hw))
  have e : ((Real.exp (pictureHeight w) / √(sqRadius w))⁻¹ *
      (Real.exp (pictureHeight v) / √(sqRadius v))) • v = w := by
    rw [mul_smul, ← pictureLift, h, pictureLift, inv_smul_smul₀ hb.ne']
  rw [← e] at hH ⊢
  exact (smul_eq_self_of_pictureHeight_eq hv (mul_pos (inv_pos.2 hb) ha) hH.symm).symm

/-- The lift takes all points with logarithms of distances between the extreme heights. -/
theorem exists_pictureLift_eq {v : ℝ × ℝ × ℝ} (hv : v ≠ 0)
    (h : logRadius v ∈ Ioo (-(1 / 4)) (27 / 20)) : ∃ w ∈ ({0}ᶜ : Set _), pictureLift w = v := by
  obtain ⟨a, ha, ha'⟩ := (((tendsto_pictureHeight_zero hv).eventually_lt_const h.1).and
    self_mem_nhdsWithin).exists
  obtain ⟨b, hb, hb'⟩ := (((tendsto_pictureHeight_atTop hv).eventually_const_lt h.2).and
    (eventually_gt_atTop a)).exists
  have hc : ContinuousOn (fun t : ℝ => pictureHeight (t • v)) (Icc a b) := fun t ht =>
    (ContinuousAt.comp (g := pictureHeight) (f := fun t : ℝ => t • v) (x := t)
      (contDiffAt_pictureHeight (smul_ne_zero (ha'.trans_le ht.1).ne' hv)).continuousAt
      (continuous_id.smul continuous_const).continuousAt).continuousWithinAt
  obtain ⟨t, ht, hH⟩ := intermediate_value_Icc hb'.le hc ⟨ha.le, hb.le⟩
  have ht0 : 0 < t := ha'.trans_le ht.1
  refine ⟨t • v, smul_ne_zero ht0.ne' hv, ?_⟩
  have hs := sqRadius_pos hv
  have he : Real.exp (pictureHeight (t • v)) = √(sqRadius v) := by
    rw [show pictureHeight (t • v) = _ from hH, logRadius, Real.sqrt_eq_rpow,
      Real.rpow_def_of_pos hs]
    ring_nf
  rw [pictureLift, he, smul_smul, sqRadius_smul, Real.sqrt_mul (sq_nonneg t),
    Real.sqrt_sq ht0.le, div_mul_eq_mul_div, mul_comm _ t,
    div_self (mul_ne_zero ht0.ne' (Real.sqrt_pos.2 hs).ne'), one_smul]

theorem det3_fderiv_comp_pos {f g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {q : ℝ × ℝ × ℝ}
    (hf : DifferentiableAt ℝ f (g q)) (hg : DifferentiableAt ℝ g q)
    (h : 0 < det3 (fderiv ℝ f (g q) (1, 0, 0)) (fderiv ℝ f (g q) (0, 1, 0))
      (fderiv ℝ f (g q) (0, 0, 1)))
    (h' : 0 < det3 (fderiv ℝ g q (1, 0, 0)) (fderiv ℝ g q (0, 1, 0)) (fderiv ℝ g q (0, 0, 1))) :
    0 < det3 (fderiv ℝ (f ∘ g) q (1, 0, 0)) (fderiv ℝ (f ∘ g) q (0, 1, 0))
      (fderiv ℝ (f ∘ g) q (0, 0, 1)) := by
  rw [fderiv_comp q hf hg]
  simp only [ContinuousLinearMap.comp_apply]
  rw [det3_map]
  exact mul_pos h h'

/-- The inverse of the lift is smooth and positive. -/
theorem contDiffAt_det3_invFunOn_pictureLift {v : ℝ × ℝ × ℝ} (hv : v ≠ 0)
    (h : logRadius v ∈ Ioo (-(1 / 4)) (27 / 20)) :
    ContDiffAt ℝ ∞ (invFunOn pictureLift {0}ᶜ) v ∧
      0 < det3 (fderiv ℝ (invFunOn pictureLift {0}ᶜ) v (1, 0, 0))
        (fderiv ℝ (invFunOn pictureLift {0}ᶜ) v (0, 1, 0))
        (fderiv ℝ (invFunOn pictureLift {0}ᶜ) v (0, 0, 1)) := by
  have hex := exists_pictureLift_eq hv h
  set g := invFunOn pictureLift ({0}ᶜ : Set (ℝ × ℝ × ℝ))
  have hw : g v ∈ ({0}ᶜ : Set (ℝ × ℝ × ℝ)) := invFunOn_mem hex
  have hgv : pictureLift (g v) = v := invFunOn_eq hex
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ pictureLift (g v) := by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ ?_
    · filter_upwards [isOpen_compl_singleton.mem_nhds hw] with w hw
      exact (contDiffAt_pictureLift hw).contMDiffAt
    · rw [mfderiv_eq_fderiv]
      have hi := injective_of_det3_pos _ (det3_fderiv_pictureLift hw)
      exact ⟨hi, (LinearMap.injective_iff_surjective (f :=
        (fderiv ℝ pictureLift (g v) : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ))).1 hi⟩
  obtain ⟨Φ, hΦ, he⟩ := hloc
  have hvt : v ∈ Φ.target := by
    rw [← hgv, he hΦ]
    exact Φ.map_source' hΦ
  have hc : ContDiffAt ℝ ∞ Φ.symm v :=
    contMDiffAt_iff_contDiffAt.1 ((Φ.symm.contMDiffOn v hvt).contMDiffAt
      (Φ.open_target.mem_nhds hvt))
  have hsv : Φ.symm v = g v := by
    conv_lhs => rw [← hgv, he hΦ]
    exact Φ.left_inv' hΦ
  have hev : g =ᶠ[𝓝 v] Φ.symm := by
    filter_upwards [Φ.open_target.mem_nhds hvt,
      hc.continuousAt.eventually_mem (isOpen_compl_singleton.mem_nhds (hsv.symm ▸ hw))]
      with y hy hy'
    refine (injOn_pictureLift hy' (invFunOn_mem ⟨_, hy', ?_⟩) ?_).symm
    · exact (he (Φ.map_target' hy)).trans (Φ.right_inv' hy)
    · rw [invFunOn_eq ⟨_, hy', (he (Φ.map_target' hy)).trans (Φ.right_inv' hy)⟩]
      exact (he (Φ.map_target' hy)).trans (Φ.right_inv' hy)
  have hg : ContDiffAt ℝ ∞ g v := hc.congr_of_eventuallyEq hev
  refine ⟨hg, ?_⟩
  have hid : (fun y => pictureLift (g y)) =ᶠ[𝓝 v] id := by
    filter_upwards [hev, Φ.open_target.mem_nhds hvt] with y hy hy'
    rw [hy]
    exact (he (Φ.map_target' hy')).trans (Φ.right_inv' hy')
  have hd := ((contDiffAt_pictureLift hw).differentiableAt (by simp)).hasFDerivAt.comp v
    (hg.differentiableAt (by simp)).hasFDerivAt
  have e := hd.unique ((hasFDerivAt_id v).congr_of_eventuallyEq hid)
  have := congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ =>
    det3 (L (1, 0, 0)) (L (0, 1, 0)) (L (0, 0, 1))) e
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id', id_eq] at this
  rw [det3_map, show det3 (1, 0, 0) (0, 1, 0) (0, 0, 1) = 1 by simp [det3]] at this
  refine pos_of_mul_pos_right ?_ (det3_fderiv_pictureLift hw).le
  rw [this]
  exact one_pos

end Lift

section Turn

theorem sqRadius_turnAboutSecond (θ : ℝ) (v : ℝ × ℝ × ℝ) :
    sqRadius (turnAboutSecond θ v) = sqRadius v := by
  simp only [sqRadius, turnAboutSecond]
  linear_combination (v.1 ^ 2 + v.2.2 ^ 2) * Real.cos_sq_add_sin_sq θ

theorem turnAboutSecond_add (θ θ' : ℝ) (v : ℝ × ℝ × ℝ) :
    turnAboutSecond θ (turnAboutSecond θ' v) = turnAboutSecond (θ + θ') v := by
  simp only [turnAboutSecond, Real.cos_add, Real.sin_add, Prod.mk.injEq]
  refine ⟨by ring, trivial, by ring⟩

theorem turnAboutSecond_zero (v : ℝ × ℝ × ℝ) : turnAboutSecond 0 v = v := by
  simp [turnAboutSecond]

theorem pictureAngle_turnAboutSecond (θ : ℝ) (v : ℝ × ℝ × ℝ) :
    pictureAngle (logRadius (turnAboutSecond θ v)) (pictureLatitude (turnAboutSecond θ v)) =
      pictureAngle (logRadius v) (pictureLatitude v) := by
  rw [logRadius, logRadius, pictureLatitude, pictureLatitude, sqRadius_turnAboutSecond]
  rfl

theorem pictureTurn_pictureTurnBack (v : ℝ × ℝ × ℝ) : pictureTurn (pictureTurnBack v) = v := by
  rw [pictureTurnBack, pictureTurn, pictureAngle_turnAboutSecond, turnAboutSecond_add,
    add_neg_cancel, turnAboutSecond_zero]

theorem pictureTurnBack_pictureTurn (v : ℝ × ℝ × ℝ) : pictureTurnBack (pictureTurn v) = v := by
  rw [pictureTurn, pictureTurnBack, pictureAngle_turnAboutSecond, turnAboutSecond_add,
    neg_add_cancel, turnAboutSecond_zero]

theorem logRadius_pictureTurnBack (v : ℝ × ℝ × ℝ) :
    logRadius (pictureTurnBack v) = logRadius v := by
  rw [logRadius, logRadius, pictureTurnBack, sqRadius_turnAboutSecond]

theorem pictureTurnBack_ne_zero {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) : pictureTurnBack v ≠ 0 :=
  ne_zero_of_sqRadius_pos (by rw [pictureTurnBack, sqRadius_turnAboutSecond]; exact sqRadius_pos hv)

theorem contDiffAt_pictureAngle {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ (fun w => pictureAngle (logRadius w) (pictureLatitude w)) v := by
  have hh := contDiffAt_logRadius hv
  have ha : ContDiffAt ℝ ∞ pictureLatitude v :=
    contDiffAt_snd.fst.div (contDiff_sqRadius.contDiffAt.sqrt (sqRadius_pos hv).ne')
      (Real.sqrt_pos.2 (sqRadius_pos hv)).ne'
  have hs : ∀ a b : ℝ, ContDiffAt ℝ ∞ (fun w => smoothStep a b (logRadius w)) v := fun a b =>
    (contDiff_smoothStep a b).contDiffAt.comp v hh
  have hl : ∀ a b : ℝ, ContDiffAt ℝ ∞ (fun w => smoothStep a b (pictureLatitude w)) v :=
    fun a b => (contDiff_smoothStep a b).contDiffAt.comp v ha
  exact contDiffAt_const.mul (((hs _ _).add ((contDiffAt_const.sub (hl _ _)).mul
    (((hs _ _).sub (contDiffAt_const.mul (hs _ _))).add (hs _ _)))).sub
      (((hl _ _).mul (hs _ _)).mul (contDiffAt_const.sub (hs _ _))))

theorem contDiffAt_pictureTurn {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) : ContDiffAt ℝ ∞ pictureTurn v := by
  have ha := contDiffAt_pictureAngle hv
  exact ((ha.cos.mul contDiffAt_fst).sub (ha.sin.mul contDiffAt_snd.snd)).prodMk
    (contDiffAt_snd.fst.prodMk ((ha.sin.mul contDiffAt_fst).add (ha.cos.mul contDiffAt_snd.snd)))

theorem contDiffAt_pictureTurnBack {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ pictureTurnBack v := by
  have ha := (contDiffAt_pictureAngle hv).neg
  exact ((ha.cos.mul contDiffAt_fst).sub (ha.sin.mul contDiffAt_snd.snd)).prodMk
    (contDiffAt_snd.fst.prodMk ((ha.sin.mul contDiffAt_fst).add (ha.cos.mul contDiffAt_snd.snd)))

/-- The turn has the determinant one. -/
theorem det3_fderiv_pictureTurnBack {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) :
    0 < det3 (fderiv ℝ pictureTurnBack v (1, 0, 0)) (fderiv ℝ pictureTurnBack v (0, 1, 0))
      (fderiv ℝ pictureTurnBack v (0, 0, 1)) := by
  set θ : ℝ × ℝ × ℝ → ℝ := fun w => -pictureAngle (logRadius w) (pictureLatitude w) with hθ
  have hd : HasFDerivAt θ (fderiv ℝ θ v) v :=
    ((contDiffAt_pictureAngle hv).neg.differentiableAt (by simp)).hasFDerivAt
  have hrot : fderiv ℝ θ v (-v.2.2, 0, v.1) = 0 := by
    have hray : HasDerivAt (fun s => turnAboutSecond s v) (-v.2.2, 0, v.1) 0 := by
      have hc := Real.hasDerivAt_cos 0
      have hs := Real.hasDerivAt_sin 0
      simpa [turnAboutSecond] using ((hc.mul_const v.1).sub (hs.mul_const v.2.2)).prodMk
        ((hasDerivAt_const (0 : ℝ) v.2.1).prodMk ((hs.mul_const v.1).add (hc.mul_const v.2.2)))
    have h1 := HasFDerivAt.comp_hasDerivAt 0
      (show HasFDerivAt θ (fderiv ℝ θ v) (turnAboutSecond 0 v) by rwa [turnAboutSecond_zero]) hray
    refine h1.unique ((hasDerivAt_const (0 : ℝ) (θ v)).congr_of_eventuallyEq
      (Eventually.of_forall fun s => ?_))
    simp [hθ, pictureAngle_turnAboutSecond]
  have hx : HasFDerivAt (fun w : ℝ × ℝ × ℝ => w.1)
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) v := hasFDerivAt_fst
  have hy : HasFDerivAt (fun w : ℝ × ℝ × ℝ => w.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) v :=
    hasFDerivAt_fst.comp v (hasFDerivAt_snd (𝕜 := ℝ))
  have hz : HasFDerivAt (fun w : ℝ × ℝ × ℝ => w.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) v :=
    hasFDerivAt_snd.comp v (hasFDerivAt_snd (𝕜 := ℝ))
  have hT : HasFDerivAt pictureTurnBack _ v :=
    ((hd.cos.mul hx).sub (hd.sin.mul hz)).prodMk (hy.prodMk ((hd.sin.mul hx).add (hd.cos.mul hz)))
  rw [hT.fderiv]
  have hlin : ∀ a c : ℝ, fderiv ℝ θ v (a, 0, c) =
      a * fderiv ℝ θ v (1, 0, 0) + c * fderiv ℝ θ v (0, 0, 1) := fun a c => by
    simp only [← smul_eq_mul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  rw [hlin] at hrot
  refine lt_of_lt_of_eq one_pos ?_
  simp [det3]
  have hcs := Real.cos_sq_add_sin_sq (θ v)
  linear_combination -hcs - (Real.cos (θ v) ^ 2 + Real.sin (θ v) ^ 2) * hrot

end Turn

section Levels

theorem crossingHeight_bounds :
    69 / 200 < crossingHeight ∧ crossingHeight < 87 / 250 := by
  rw [crossingHeight]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- Below the turn the direction is unturned. -/
theorem pictureAngle_of_le {h : ℝ} (hh : h ≤ -(17 / 250)) (a : ℝ) : pictureAngle h a = 0 := by
  rw [pictureAngle, crossingStep, smoothStep_of_le (a := crossingHeight - 1 / 10) (by linarith)
      (by linarith [crossingHeight_bounds.1]),
    smoothStep_of_le (by norm_num) hh, smoothStep_of_le (a := (191 / 200 : ℝ)) (by norm_num)
      (by linarith)]
  ring

/-- In the middle the turn is that of the crossings, less the share of the front. -/
theorem pictureAngle_of_mem {h : ℝ} (hh : h ∈ Icc (-(51 / 1000)) (191 / 200)) (a : ℝ) :
    pictureAngle h a = Real.pi / 2 * (crossingTurn h a - frontSwitch a * crossingStep h) := by
  rw [pictureAngle, crossingTurn, topStep,
    smoothStep_of_le (a := (27 / 20 - (53 / 400) ^ 2 / 20 : ℝ)) (by norm_num)
      (by linarith [hh.2]),
    smoothStep_of_ge (b := -(51 / 1000 : ℝ)) (by norm_num) hh.1,
    smoothStep_of_le (a := (191 / 200 : ℝ)) (by norm_num) hh.2]
  ring

/-- At the two lower levels only the back is turned. -/
theorem pictureAngle_of_mem_low {h : ℝ}
    (hh : h ∈ Icc (-(51 / 1000)) (crossingHeight - 1 / 10)) (a : ℝ) :
    pictureAngle h a = Real.pi / 2 * crossingSwitch a := by
  rw [pictureAngle_of_mem ⟨hh.1, by linarith [hh.2, crossingHeight_bounds.2]⟩, crossingTurn,
    crossingStep, smoothStep_of_le (by linarith) hh.2]
  ring

/-- At the two upper levels all but the back and the front is turned. -/
theorem pictureAngle_of_mem_high {h : ℝ}
    (hh : h ∈ Icc (crossingHeight + 1 / 10) (191 / 200)) (a : ℝ) :
    pictureAngle h a = Real.pi / 2 * (1 - crossingSwitch a - frontSwitch a) := by
  rw [pictureAngle_of_mem ⟨by linarith [hh.1, crossingHeight_bounds.1], hh.2⟩, crossingTurn,
    crossingStep, smoothStep_of_ge (by linarith) hh.1]
  ring

/-- Above the middle all but the front is turned by a right angle, the front with the step of
the top. -/
theorem pictureAngle_of_ge {h : ℝ} (hh : 39 / 40 ≤ h) (a : ℝ) :
    pictureAngle h a = Real.pi / 2 * (1 - frontSwitch a * (1 - topStep h)) := by
  rw [pictureAngle, crossingStep, smoothStep_of_ge (b := crossingHeight + 1 / 10) (by linarith)
      (by linarith [crossingHeight_bounds.2]),
    smoothStep_of_ge (b := -(51 / 1000 : ℝ)) (by norm_num) (by linarith),
    smoothStep_of_ge (b := (39 / 40 : ℝ)) (by norm_num) hh]
  ring

end Levels

section Slab

theorem arsinh_ten_pos : 0 < Real.arsinh 10 :=
  Real.arsinh_pos_iff.2 (by norm_num)

theorem slabGrow_slabShrink (r : ℝ) : slabGrow (slabShrink r) = r := by
  rw [slabGrow, slabShrink, mul_div_cancel₀ _ (by linarith [arsinh_ten_pos] :
    4 * Real.arsinh 10 ≠ 0), Real.sinh_arsinh, mul_div_cancel_left₀ _ (by norm_num : (10:ℝ) ≠ 0)]

theorem slabShrink_slabGrow (u : ℝ) : slabShrink (slabGrow u) = u := by
  rw [slabGrow, slabShrink, mul_div_cancel₀ _ (by norm_num : (10 : ℝ) ≠ 0), Real.arsinh_sinh,
    mul_div_cancel_left₀ _ (by linarith [arsinh_ten_pos] : 4 * Real.arsinh 10 ≠ 0)]

theorem slabSquares_add_one_pos (q : ℝ × ℝ × ℝ) : 0 < slabSquares q + 1 := by
  rw [slabSquares]
  positivity

theorem sqRadius_slabVector (q : ℝ × ℝ × ℝ) :
    sqRadius (slabVector q) = Real.exp (8 / 5 * q.2.2 - 1 / 4) ^ 2 := by
  have h := slabSquares_add_one_pos q
  rw [slabVector, sqRadius_smul]
  simp only [sqRadius, slabSquares] at h ⊢
  set a := slabGrow (q.1 - 1 / 2)
  set b := slabGrow (q.2.1 - 1 / 2)
  field_simp
  rw [Real.sq_sqrt zero_le_two]
  ring

theorem slabVector_ne_zero (q : ℝ × ℝ × ℝ) : slabVector q ≠ 0 :=
  ne_zero_of_sqRadius_pos (by rw [sqRadius_slabVector]; positivity)

theorem logRadius_slabVector (q : ℝ × ℝ × ℝ) :
    logRadius (slabVector q) = 8 / 5 * q.2.2 - 1 / 4 := by
  rw [logRadius, sqRadius_slabVector, Real.log_pow, Real.log_exp]
  push_cast
  ring

theorem pictureSlab_slabVector (q : ℝ × ℝ × ℝ) : pictureSlab (slabVector q) = q := by
  have h := slabSquares_add_one_pos q
  set e := Real.exp (8 / 5 * q.2.2 - 1 / 4) with he
  have he0 : 0 < e := Real.exp_pos _
  have hden : √(sqRadius (slabVector q)) -
      ((slabVector q).2.1 + (slabVector q).2.2) / √2 = 2 * e / (slabSquares q + 1) := by
    rw [sqRadius_slabVector, Real.sqrt_sq (Real.exp_pos _).le, ← he]
    simp only [slabVector, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← he]
    field_simp
    rw [Real.sq_sqrt zero_le_two]
    ring
  rw [pictureSlab, hden, logRadius_slabVector]
  have e1 : (slabVector q).1 / (2 * e / (slabSquares q + 1)) = slabGrow (q.1 - 1 / 2) := by
    simp only [slabVector, Prod.smul_fst, smul_eq_mul, ← he]
    field_simp
  have e2 : ((slabVector q).2.2 - (slabVector q).2.1) / √2 / (2 * e / (slabSquares q + 1)) =
      slabGrow (q.2.1 - 1 / 2) := by
    simp only [slabVector, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← he]
    field_simp
    rw [Real.sq_sqrt zero_le_two]
    ring
  rw [e1, e2, slabShrink_slabGrow, slabShrink_slabGrow]
  refine Prod.ext (by ring) (Prod.ext (by ring) ?_)
  ring

theorem slabVector_pictureSlab {v : ℝ × ℝ × ℝ} (hv : v ≠ 0)
    (h : (v.2.1 + v.2.2) / √2 ≠ √(sqRadius v)) : slabVector (pictureSlab v) = v := by
  have hs := sqRadius_pos hv
  set ρ := √(sqRadius v) with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 hs
  have hρ2 : ρ ^ 2 = v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 := by rw [hρ, Real.sq_sqrt hs.le, sqRadius]
  set c := (v.2.1 + v.2.2) / √2 with hc
  set d := (v.2.2 - v.2.1) / √2 with hd
  have h2 := Real.sq_sqrt (zero_le_two (α := ℝ))
  have hcd : c ^ 2 + d ^ 2 = v.2.1 ^ 2 + v.2.2 ^ 2 := by
    rw [hc, hd, div_pow, div_pow, h2]
    ring
  have hne : ρ - c ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  have hN : slabSquares (pictureSlab v) + 1 = 2 * ρ / (ρ - c) := by
    simp only [slabSquares, pictureSlab, add_sub_cancel_left, slabGrow_slabShrink, ← hρ, ← hc, ← hd]
    field_simp
    linear_combination hcd - hρ2
  have hN' : slabSquares (pictureSlab v) - 1 = 2 * c / (ρ - c) := by
    rw [show slabSquares (pictureSlab v) - 1 = slabSquares (pictureSlab v) + 1 - 2 by ring, hN]
    field_simp
    ring
  have hexp : Real.exp (8 / 5 * (pictureSlab v).2.2 - 1 / 4) = ρ := by
    simp only [pictureSlab]
    rw [show 8 / 5 * (5 / 8 * (logRadius v + 1 / 4)) - 1 / 4 = logRadius v by ring, logRadius, hρ,
      Real.sqrt_eq_rpow, Real.rpow_def_of_pos hs]
    ring_nf
  rw [slabVector, hexp, hN, hN']
  simp only [pictureSlab, add_sub_cancel_left, slabGrow_slabShrink, ← hρ, ← hc, ← hd,
    Prod.smul_mk, smul_eq_mul]
  have hy : v.2.1 = (c - d) / √2 := by rw [hc, hd]; field_simp; rw [h2]; ring
  have hz : v.2.2 = (c + d) / √2 := by rw [hc, hd]; field_simp; rw [h2]; ring
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · field_simp
  · rw [hy]
    field_simp
  · rw [hz]
    field_simp

theorem contDiff_slabVector : ContDiff ℝ ∞ slabVector := by
  have hg : ContDiff ℝ ∞ slabGrow :=
    (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)).div_const _
  have ha : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => slabGrow (q.1 - 1 / 2) :=
    hg.comp (contDiff_fst.sub contDiff_const)
  have hb : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => slabGrow (q.2.1 - 1 / 2) :=
    hg.comp (contDiff_snd.fst.sub contDiff_const)
  have hn : ContDiff ℝ ∞ slabSquares := (ha.pow 2).add (hb.pow 2)
  refine (((contDiff_const.mul contDiff_snd.snd).sub contDiff_const).exp.div
    (hn.add contDiff_const) fun q => (slabSquares_add_one_pos q).ne').smul
    ((contDiff_const.mul ha).prodMk ((((hn.sub contDiff_const).sub
      (contDiff_const.mul hb)).div_const _).prodMk
      (((hn.sub contDiff_const).add (contDiff_const.mul hb)).div_const _)))

theorem det3_fderiv_slabVector (q : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ slabVector q (1, 0, 0)) (fderiv ℝ slabVector q (0, 1, 0))
      (fderiv ℝ slabVector q (0, 0, 1)) := by
  set k := 4 * Real.arsinh 10 with hk
  set a := slabGrow (q.1 - 1 / 2) with ha
  set b := slabGrow (q.2.1 - 1 / 2) with hb
  set A := Real.cosh (k * (q.1 - 1 / 2)) * k / 10 with hA
  set B := Real.cosh (k * (q.2.1 - 1 / 2)) * k / 10 with hB
  have hk0 : 0 < k := by linarith [arsinh_ten_pos]
  have hy : HasFDerivAt (fun w : ℝ × ℝ × ℝ => w.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) q :=
    hasFDerivAt_fst.comp q (hasFDerivAt_snd (𝕜 := ℝ))
  have hz : HasFDerivAt (fun w : ℝ × ℝ × ℝ => w.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) q :=
    hasFDerivAt_snd.comp q (hasFDerivAt_snd (𝕜 := ℝ))
  have hga : HasFDerivAt (fun w : ℝ × ℝ × ℝ => slabGrow (w.1 - 1 / 2))
      (A • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) q := by
    simp only [slabGrow, div_eq_mul_inv (b := (10 : ℝ))]
    refine ((((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).sub_const (1 / 2 : ℝ)).const_mul k).sinh
      |>.mul_const (10 : ℝ)⁻¹).congr_fderiv ?_
    rw [hA, smul_smul, smul_smul]
    ring_nf
  have hgb : HasFDerivAt (fun w : ℝ × ℝ × ℝ => slabGrow (w.2.1 - 1 / 2))
      (B • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) q := by
    simp only [slabGrow, div_eq_mul_inv (b := (10 : ℝ))]
    refine ((((hy.sub_const (1 / 2 : ℝ)).const_mul k).sinh).mul_const (10 : ℝ)⁻¹).congr_fderiv ?_
    rw [hB, smul_smul, smul_smul]
    ring_nf
  have hn : HasFDerivAt slabSquares _ q := (hga.pow 2).add (hgb.pow 2)
  set φ : ℝ × ℝ × ℝ → ℝ := fun w => Real.exp (8 / 5 * w.2.2 - 1 / 4) / (slabSquares w + 1) with hφ
  have hφd : DifferentiableAt ℝ φ q := by
    have h1 : DifferentiableAt ℝ (fun w => slabSquares w + 1) q :=
      hn.differentiableAt.add_const 1
    simpa [hφ, div_eq_mul_inv] using
      (((hz.const_mul (8 / 5 : ℝ)).sub_const (1 / 4 : ℝ)).exp).differentiableAt.fun_mul
        (h1.fun_inv (slabSquares_add_one_pos q).ne')
  set N : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun w => (2 * slabGrow (w.1 - 1 / 2),
    (slabSquares w - 1 - 2 * slabGrow (w.2.1 - 1 / 2)) / √2,
    (slabSquares w - 1 + 2 * slabGrow (w.2.1 - 1 / 2)) / √2) with hN
  have hNd : HasFDerivAt N _ q := (hga.const_mul 2).prodMk
    ((((hn.sub_const (1 : ℝ)).sub (hgb.const_mul 2)).mul_const (√2)⁻¹).prodMk
      (((hn.sub_const (1 : ℝ)).add (hgb.const_mul 2)).mul_const (√2)⁻¹))
  have hd : HasFDerivAt slabVector _ q := hφd.hasFDerivAt.smul hNd
  have hφz : fderiv ℝ φ q (0, 0, 1) = 8 / 5 * φ q := by
    have hl : HasDerivAt (fun t : ℝ => ((q.1, q.2.1, t) : ℝ × ℝ × ℝ)) (0, 0, 1) q.2.2 :=
      (hasDerivAt_const _ q.1).prodMk ((hasDerivAt_const _ q.2.1).prodMk (hasDerivAt_id _))
    have h1 := HasFDerivAt.comp_hasDerivAt q.2.2 (f := fun t : ℝ => ((q.1, q.2.1, t) : ℝ × ℝ × ℝ))
      hφd.hasFDerivAt hl
    refine h1.unique ?_
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (8 / 5 * t - 1 / 4) / (slabSquares q + 1))
        (Real.exp (8 / 5 * q.2.2 - 1 / 4) * (8 / 5) / (slabSquares q + 1)) q.2.2 := by
      simpa using ((((hasDerivAt_id q.2.2).const_mul (8 / 5 : ℝ)).sub_const
        (1 / 4 : ℝ)).exp).div_const (slabSquares q + 1)
    refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => rfl)
    rw [hφ]
    ring
  rw [hd.fderiv]
  refine lt_of_lt_of_eq (show (0 : ℝ) < 32 / 5 * φ q ^ 3 * A * B * (slabSquares q + 1) by
    have := slabSquares_add_one_pos q
    have := Real.cosh_pos (k * (q.1 - 1 / 2))
    have := Real.cosh_pos (k * (q.2.1 - 1 / 2))
    positivity) ?_
  simp [det3, hφz, slabSquares]
  field_simp
  rw [Real.sq_sqrt zero_le_two]
  ring

theorem contDiffAt_pictureSlab {v : ℝ × ℝ × ℝ} (hv : v ≠ 0)
    (h : (v.2.1 + v.2.2) / √2 ≠ √(sqRadius v)) : ContDiffAt ℝ ∞ pictureSlab v := by
  have hden : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ × ℝ => √(sqRadius w) - (w.2.1 + w.2.2) / √2) v :=
    (contDiff_sqRadius.contDiffAt.sqrt (sqRadius_pos hv).ne').sub
      ((contDiffAt_snd.fst.add contDiffAt_snd.snd).div_const _)
  have hne : √(sqRadius v) - (v.2.1 + v.2.2) / √2 ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  have hk : ContDiff ℝ ∞ slabShrink :=
    (Real.contDiff_arsinh.comp (contDiff_const.mul contDiff_id)).div_const _
  exact (contDiffAt_const.add (hk.contDiffAt.comp v (contDiffAt_fst.div hden hne))).prodMk
    ((contDiffAt_const.add (hk.contDiffAt.comp v
      (((contDiffAt_snd.snd.sub contDiffAt_snd.fst).div_const _).div hden hne))).prodMk
      (contDiffAt_const.mul ((contDiffAt_logRadius hv).add contDiffAt_const)))

theorem logRadius_mem_of_mem_coneSlab {q : ℝ × ℝ × ℝ} (hq : q ∈ coneSlab) :
    logRadius (pictureTurnBack (slabVector q)) ∈ Ioo (-(1 / 4)) (27 / 20) := by
  rw [logRadius_pictureTurnBack, logRadius_slabVector]
  exact ⟨by linarith [hq.1], by linarith [hq.2]⟩

end Slab

/-- The coordinates invert the chart. -/
theorem slabCoord_pictureChart {q : ℝ × ℝ × ℝ} (hq : q ∈ coneSlab) :
    slabCoord (pictureChart q) = q := by
  rw [slabCoord, pictureChart, pictureCoords_picturePoint,
    invFunOn_eq (exists_pictureLift_eq (pictureTurnBack_ne_zero (slabVector_ne_zero q))
      (logRadius_mem_of_mem_coneSlab hq)), pictureTurn_pictureTurnBack, pictureSlab_slabVector]

theorem injOn_pictureChart : InjOn pictureChart coneSlab := fun q hq q' hq' h => by
  rw [← slabCoord_pictureChart hq, h, slabCoord_pictureChart hq']

/-- The coordinates of a point off the centres lie in the slab. -/
theorem slabCoord_mem_coneSlab {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : pictureCoords x ≠ 0) : slabCoord x ∈ coneSlab := by
  have h := pictureHeight_mem hx
  have e : logRadius (pictureTurn (pictureLift (pictureCoords x))) =
      pictureHeight (pictureCoords x) := by
    rw [← logRadius_pictureTurnBack, pictureTurnBack_pictureTurn, logRadius_pictureLift hx]
  show 5 / 8 * (logRadius _ + 1 / 4) ∈ Ioo (0 : ℝ) 1
  rw [e]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- **The chart takes every point off the centres and the missing line.** -/
theorem pictureChart_slabCoord {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x.1 0 ≠ 1)
    (hx' : pictureCoords x ≠ 0)
    (hN : ((pictureTurn (pictureLift (pictureCoords x))).2.1 +
        (pictureTurn (pictureLift (pictureCoords x))).2.2) / √2 ≠
      √(sqRadius (pictureTurn (pictureLift (pictureCoords x))))) :
    pictureChart (slabCoord x) = x := by
  have hne : pictureTurn (pictureLift (pictureCoords x)) ≠ 0 := by
    refine ne_zero_of_sqRadius_pos ?_
    rw [pictureTurn, sqRadius_turnAboutSecond]
    exact sqRadius_pos (pictureLift_ne_zero hx')
  rw [pictureChart, slabCoord, slabVector_pictureSlab hne hN, pictureTurnBack_pictureTurn,
    injOn_pictureLift.leftInvOn_invFunOn hx', picturePoint_pictureCoords hx]

/-- The coordinates are smooth off the centres and the missing line. -/
theorem contMDiffAt_slabCoord {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x.1 0 ≠ 1)
    (hx' : pictureCoords x ≠ 0)
    (hN : ((pictureTurn (pictureLift (pictureCoords x))).2.1 +
        (pictureTurn (pictureLift (pictureCoords x))).2.2) / √2 ≠
      √(sqRadius (pictureTurn (pictureLift (pictureCoords x))))) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ slabCoord x := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set c : EuclideanSpace ℝ (Fin 4) → ℝ × ℝ × ℝ := fun y =>
    (-(y 1) / (1 - y 0), y 2 / (1 - y 0) - 1, y 3 / (1 - y 0))
  have hc : ContDiffAt ℝ ∞ c x.1 := by
    have he : ∀ i, ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 4) => y i) x.1 :=
      contDiffAt_euclidean.1 contDiffAt_id
    have hd := (contDiffAt_const (c := (1 : ℝ))).sub (he 0)
    have hne : 1 - x.1 0 ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
    exact ((he 1).neg.div hd hne).prodMk
      ((((he 2).div hd hne).sub contDiffAt_const).prodMk ((he 3).div hd hne))
  have hcx : c x.1 = pictureCoords x := (pictureCoords_eq x).symm
  have hne : pictureTurn (pictureLift (pictureCoords x)) ≠ 0 := by
    refine ne_zero_of_sqRadius_pos ?_
    rw [pictureTurn, sqRadius_turnAboutSecond]
    exact sqRadius_pos (pictureLift_ne_zero hx')
  have hf : ContDiffAt ℝ ∞ (fun y => pictureSlab (pictureTurn (pictureLift (c y)))) x.1 := by
    refine ContDiffAt.comp (g := fun v => pictureSlab (pictureTurn (pictureLift v))) x.1 ?_ hc
    rw [hcx]
    exact ContDiffAt.comp (g := pictureSlab) (pictureCoords x) (contDiffAt_pictureSlab hne hN)
      (ContDiffAt.comp (g := pictureTurn) (pictureCoords x)
        (contDiffAt_pictureTurn (pictureLift_ne_zero hx')) (contDiffAt_pictureLift hx'))
  refine (hf.contMDiffAt.comp x contMDiff_coe_sphere.contMDiffAt).congr_of_eventuallyEq
    (Eventually.of_forall fun y => ?_)
  simp only [Function.comp_apply, slabCoord, c, ← pictureCoords_eq]

theorem contDiffAt_det3_chartSpace {q : ℝ × ℝ × ℝ} (hq : q ∈ coneSlab) :
    ContDiffAt ℝ ∞ (fun q => invFunOn pictureLift {0}ᶜ (pictureTurnBack (slabVector q))) q ∧
      0 < det3
        (fderiv ℝ (fun q => invFunOn pictureLift {0}ᶜ (pictureTurnBack (slabVector q))) q (1, 0, 0))
        (fderiv ℝ (fun q => invFunOn pictureLift {0}ᶜ (pictureTurnBack (slabVector q))) q (0, 1, 0))
        (fderiv ℝ (fun q => invFunOn pictureLift {0}ᶜ (pictureTurnBack (slabVector q))) q
          (0, 0, 1)) := by
  have hv := slabVector_ne_zero q
  obtain ⟨hi, hdet⟩ := contDiffAt_det3_invFunOn_pictureLift (pictureTurnBack_ne_zero hv)
    (logRadius_mem_of_mem_coneSlab hq)
  have hT := contDiffAt_pictureTurnBack hv
  have hTs : ContDiffAt ℝ ∞ (pictureTurnBack ∘ slabVector) q :=
    hT.comp q contDiff_slabVector.contDiffAt
  refine ⟨ContDiffAt.comp (g := invFunOn pictureLift {0}ᶜ) q hi hTs, ?_⟩
  exact det3_fderiv_comp_pos (g := pictureTurnBack ∘ slabVector) (hi.differentiableAt (by simp))
    (hTs.differentiableAt (by simp)) hdet
    (det3_fderiv_comp_pos (hT.differentiableAt (by simp))
      (contDiff_slabVector.differentiable (by simp) q) (det3_fderiv_pictureTurnBack hv)
      (det3_fderiv_slabVector q))

theorem contMDiffOn_pictureChart :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ pictureChart coneSlab := fun q hq =>
  ((contMDiff_picturePoint _).comp q
    (contDiffAt_det3_chartSpace hq).1.contMDiffAt).contMDiffWithinAt

theorem preservesAt_pictureChart {q : ℝ × ℝ × ℝ} (hq : q ∈ coneSlab) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.sphereOrientation 3) pictureChart q :=
  (preservesAt_picturePoint _).comp
    (preservesAt_space_of_det3_pos (contDiffAt_det3_chartSpace hq).2)
    (contMDiff_picturePoint.mdifferentiable (by simp) _)
    ((contDiffAt_det3_chartSpace hq).1.contMDiffAt.mdifferentiableAt (by simp))

end BordismPresentation.ModularFunctor

end
