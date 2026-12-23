/-
The motion of the plane of a crossing.
-/
import Canon.Lemmas.Surface.PlanarHalfTwist
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Radial
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Slide
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The motion of a crossing

The points `1` and `-1` change places along the path of the crossing in the cube, through the
upper half plane for `1`: an axis turn, turns back about both points and a scaling move a small
disc about each of them by a positive scalar and a translation.

## Main definitions

* `BordismPresentation.ModularFunctor.crossPoint`: the path of the point `1`.
* `BordismPresentation.ModularFunctor.crossBase`: the motion.

## Main results

* `BordismPresentation.ModularFunctor.eventually_crossBase`.
* `BordismPresentation.ModularFunctor.crossBase_of_le_norm`.
-/

open scoped ContDiff Topology
open Set Filter RibbonGraphB Surface.PlanarHalfTwist

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The path of the point `1` under a crossing. -/
def crossPoint (t : ℝ) : ℂ :=
  ⟨1 - 2 * smoothStep (4 / 9) (5 / 9) t,
    (smoothStep (1 / 9) (2 / 9) t - smoothStep (7 / 9) (8 / 9) t) / 4⟩

theorem crossPoint_of_le {t : ℝ} (ht : t ≤ 1 / 12) : crossPoint t = 1 := by
  rw [crossPoint, smoothStep_of_le (by norm_num) (by linarith),
    smoothStep_of_le (by norm_num) (by linarith), smoothStep_of_le (by norm_num) (by linarith)]
  apply Complex.ext <;> simp

theorem crossPoint_of_ge {t : ℝ} (ht : 11 / 12 ≤ t) : crossPoint t = -1 := by
  rw [crossPoint, smoothStep_of_ge (by norm_num) (by linarith),
    smoothStep_of_ge (by norm_num) (by linarith), smoothStep_of_ge (by norm_num) (by linarith)]
  apply Complex.ext <;> simp
  norm_num

theorem crossPoint_im_mem (t : ℝ) : (crossPoint t).im ∈ Icc (0 : ℝ) (1 / 4) := by
  refine ⟨?_, ?_⟩ <;> show _ ≤ _ <;> dsimp only [crossPoint]
  · rcases le_or_gt t (7 / 9) with h | h
    · rw [smoothStep_of_le (show (7 / 9 : ℝ) < 8 / 9 by norm_num) h]
      linarith [smoothStep_nonneg (1 / 9 : ℝ) (2 / 9) t]
    · rw [smoothStep_of_ge (show (1 / 9 : ℝ) < 2 / 9 by norm_num) (show 2 / 9 ≤ t by linarith)]
      linarith [smoothStep_le_one (7 / 9 : ℝ) (8 / 9) t]
  · linarith [smoothStep_nonneg (7 / 9 : ℝ) (8 / 9) t, smoothStep_le_one (1 / 9 : ℝ) (2 / 9) t]

theorem crossPoint_re_mem (t : ℝ) : (crossPoint t).re ∈ Icc (-1 : ℝ) 1 := by
  have h0 := smoothStep_nonneg (4 / 9 : ℝ) (5 / 9) t
  have h1 := smoothStep_le_one (4 / 9 : ℝ) (5 / 9) t
  constructor <;> show _ ≤ _ <;> dsimp only [crossPoint] <;> linarith

theorem crossPoint_re_ne_zero_or (t : ℝ) : 0 < (crossPoint t).im ∨ (crossPoint t).re ≠ 0 := by
  rcases le_or_gt t (4 / 9) with h | h
  · right
    dsimp only [crossPoint]
    rw [smoothStep_of_le (by norm_num) h]
    norm_num
  rcases le_or_gt (5 / 9) t with h' | h'
  · right
    dsimp only [crossPoint]
    rw [smoothStep_of_ge (by norm_num) h']
    norm_num
  · left
    dsimp only [crossPoint]
    rw [smoothStep_of_ge (show (1 / 9 : ℝ) < 2 / 9 by norm_num) (show 2 / 9 ≤ t by linarith),
      smoothStep_of_le (show (7 / 9 : ℝ) < 8 / 9 by norm_num) (show t ≤ 7 / 9 by linarith)]
    norm_num

theorem crossPoint_ne_zero (t : ℝ) : crossPoint t ≠ 0 := fun h => by
  rcases crossPoint_re_ne_zero_or t with h' | h' <;> simp [h] at h'

theorem contDiff_crossPoint : ContDiff ℝ ∞ crossPoint := by
  rw [show crossPoint = fun t : ℝ => Complex.equivRealProdCLM.symm
      (1 - 2 * smoothStep (4 / 9) (5 / 9) t,
        (smoothStep (1 / 9) (2 / 9) t - smoothStep (7 / 9) (8 / 9) t) / 4) from
    funext fun t => by apply Complex.ext <;> simp [crossPoint]]
  exact Complex.equivRealProdCLM.symm.contDiff.comp
    ((contDiff_const.sub (contDiff_const.mul (contDiff_smoothStep _ _))).prodMk
      (((contDiff_smoothStep _ _).sub (contDiff_smoothStep _ _)).div_const _))

/-- The angle of the path. -/
def crossAngle (t : ℝ) : ℝ :=
  (Complex.log (-Complex.I * crossPoint t)).im + Real.pi / 2

theorem contDiff_crossAngle : ContDiff ℝ ∞ crossAngle := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  have hs : -Complex.I * crossPoint t ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    rcases crossPoint_re_ne_zero_or t with h | h
    · exact Or.inl (by simpa using h)
    · exact Or.inr (by simpa using h)
  exact ((Complex.imCLM.contDiff.contDiffAt.comp t
    (((Complex.contDiffAt_log hs).restrict_scalars ℝ).comp t
      (contDiff_const.mul contDiff_crossPoint).contDiffAt))).add contDiffAt_const

theorem crossAngle_of_le {t : ℝ} (ht : t ≤ 1 / 12) : crossAngle t = 0 := by
  rw [crossAngle, crossPoint_of_le ht, mul_one, Complex.log_im, Complex.arg_neg_I]
  ring

theorem crossAngle_of_ge {t : ℝ} (ht : 11 / 12 ≤ t) : crossAngle t = Real.pi := by
  rw [crossAngle, crossPoint_of_ge ht, neg_mul_neg, mul_one, Complex.log_im, Complex.arg_I]
  ring

/-- **The polar form of the path.** -/
theorem norm_mul_exp_crossAngle (t : ℝ) :
    (‖crossPoint t‖ : ℂ) * Complex.exp ((crossAngle t : ℝ) * Complex.I) = crossPoint t := by
  have h := Complex.norm_mul_exp_arg_mul_I (-Complex.I * crossPoint t)
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul] at h
  rw [crossAngle, Complex.log_im, Complex.ofReal_add, add_mul, Complex.exp_add,
    show ((Real.pi / 2 : ℝ) : ℂ) * Complex.I = (Real.pi / 2 * Complex.I : ℂ) by push_cast; ring,
    Complex.exp_pi_div_two_mul_I, ← mul_assoc, h]
  rw [neg_mul, neg_mul, mul_comm Complex.I, mul_assoc, Complex.I_mul_I]
  ring

theorem norm_crossPoint_le (t : ℝ) : ‖crossPoint t‖ ≤ 10 / 9 := by
  obtain ⟨a, b⟩ := crossPoint_re_mem t
  obtain ⟨c, d⟩ := crossPoint_im_mem t
  have h := Complex.sq_norm (crossPoint t)
  rw [Complex.normSq_apply] at h
  nlinarith [norm_nonneg (crossPoint t)]

namespace PlaneMotion

theorem injective_fderiv (φ : PlaneMotion) (t : ℝ) (w : ℂ) :
    Function.Injective (fderiv ℝ (φ t) w) := by
  have h1 := ((φ.symm.contDiff_apply t).differentiable (by simp) (φ t w)).hasFDerivAt
  have h2 := ((φ.contDiff_apply t).differentiable (by simp) w).hasFDerivAt
  have h := (h1.comp w h2).congr_of_eventuallyEq (f₁ := id)
    (Eventually.of_forall fun v => (φ.left_inv t v).symm)
  have e := h.unique (hasFDerivAt_id w)
  exact Function.LeftInverse.injective fun v => DFunLike.congr_fun e v

end PlaneMotion

/-- Turns of a disc about `c` by a changing angle. -/
def rotMotion (c : ℂ) (a b : ℝ) (hab : a < b) (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (h0 : ∀ t ≤ (1 / 12 : ℝ), g t = 0) (h1 : ∀ t, (11 / 12 : ℝ) ≤ t → g t = g 1) :
    PlaneMotion where
  toFun t w := Surface.PlanarHalfTwist.rotation c a b (g t, w)
  invFun t w := Surface.PlanarHalfTwist.rotation c a b (-g t, w)
  left_inv _ _ := rotation_neg_rotation _ _ _ _ _
  right_inv _ _ := rotation_rotation_neg _ _ _ _ _
  contDiff_toFun := (contDiff_rotation _ _ _).comp ((hg.comp contDiff_fst).prodMk contDiff_snd)
  contDiff_invFun :=
    (contDiff_rotation _ _ _).comp ((hg.comp contDiff_fst).neg.prodMk contDiff_snd)
  of_le t ht w := by rw [h0 t ht, rotation_zero]
  of_ge t ht := by funext w; rw [h1 t ht]
  exists_fixed := ⟨‖c‖ + |b| + 1, fun t w hw => rotation_of_ge hab _ (by
    have h := norm_sub_norm_le w c
    have : |b| + 1 ≤ ‖w - c‖ := by linarith
    nlinarith [le_abs_self b, abs_nonneg b])⟩

theorem rotMotion_apply (c : ℂ) (a b : ℝ) (hab : a < b) (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (h0)
    (h1) (t : ℝ) (w : ℂ) : rotMotion c a b hab g hg h0 h1 t w =
      Surface.PlanarHalfTwist.rotation c a b (g t, w) :=
  rfl

/-- The scaling by `9 / 10` as the end of a motion. -/
def shrinkMotion : PlaneMotion :=
  PlaneMotion.ofBijective (fun t v => radialScale (1 - smoothStep (1 / 3) (2 / 3) t / 10) v)
    (contDiff_radialScale.comp
      (((contDiff_const (c := (1 : ℝ))).sub
        (((contDiff_smoothStep (1 / 3) (2 / 3)).comp contDiff_fst).div_const 10)).prodMk
        contDiff_snd))
    (fun t => bijective_radialScale (by linarith [smoothStep_le_one (1 / 3 : ℝ) (2 / 3) t])
      (by linarith [smoothStep_nonneg (1 / 3 : ℝ) (2 / 3) t]))
    (fun t => injective_fderiv_radialScale
      (by linarith [smoothStep_le_one (1 / 3 : ℝ) (2 / 3) t])
      (by linarith [smoothStep_nonneg (1 / 3 : ℝ) (2 / 3) t]))
    (fun t ht w => by
      rw [smoothStep_of_le (by norm_num) (by linarith), zero_div, sub_zero, radialScale_one])
    (fun t ht => by
      funext w
      rw [smoothStep_of_ge (by norm_num) (by linarith),
        smoothStep_of_ge (by norm_num) (by norm_num)])
    ⟨2, fun _ _ hw => radialScale_of_ge _ hw⟩

theorem shrinkMotion_one (v : ℂ) : shrinkMotion 1 v = radialScale (9 / 10) v := by
  show radialScale (1 - smoothStep (1 / 3) (2 / 3) 1 / 10) v = _
  rw [smoothStep_of_ge (by norm_num) (by norm_num)]
  norm_num

theorem shrinkMotion_symm_of_le {v : ℂ} (h : ‖v‖ ≤ 27 / 25) :
    shrinkMotion.symm 1 v = (10 / 9 : ℝ) • v := by
  have h' : ‖(10 / 9 : ℝ) • v‖ ≤ 6 / 5 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  conv_lhs => rw [show v = shrinkMotion 1 ((10 / 9 : ℝ) • v) by
    rw [shrinkMotion_one, radialScale_of_le h', smul_smul]; norm_num]
  exact shrinkMotion.left_inv 1 _

theorem shrinkMotion_symm_of_ge {v : ℂ} (h : 2 ≤ ‖v‖) : shrinkMotion.symm 1 v = v := by
  conv_lhs => rw [show v = shrinkMotion 1 v by rw [shrinkMotion_one, radialScale_of_ge _ h]]
  exact shrinkMotion.left_inv 1 _

theorem crossScale_pos (t : ℝ) : 0 < 9 / 10 * ‖crossPoint t‖ ∧ 9 / 10 * ‖crossPoint t‖ ≤ 1 :=
  ⟨mul_pos (by norm_num) (norm_pos_iff.2 (crossPoint_ne_zero t)),
    by linarith [norm_crossPoint_le t]⟩

/-- The scalings along the path. -/
def crossScale : PlaneMotion :=
  PlaneMotion.ofBijective
    (fun t v => radialScale (9 / 10 * ‖crossPoint t‖) (shrinkMotion.symm 1 v))
    (contDiff_radialScale.comp ((contDiff_const.mul
      ((contDiff_crossPoint.norm ℝ crossPoint_ne_zero).comp contDiff_fst)).prodMk
        ((shrinkMotion.symm.contDiff_apply 1).comp contDiff_snd)))
    (fun t => (bijective_radialScale (crossScale_pos t).1 (crossScale_pos t).2).comp
      (shrinkMotion.symm.bijective 1))
    (fun t w => by
      have h1 : ContDiff ℝ ∞ (radialScale (9 / 10 * ‖crossPoint t‖)) :=
        contDiff_radialScale.comp (contDiff_const.prodMk contDiff_id)
      have h := (h1.differentiable (by simp) (shrinkMotion.symm 1 w)).hasFDerivAt.comp w
        ((shrinkMotion.symm.contDiff_apply 1).differentiable (by simp) w).hasFDerivAt
      rw [show fderiv ℝ (fun v => radialScale (9 / 10 * ‖crossPoint t‖)
        (shrinkMotion.symm 1 v)) w = _ from h.fderiv]
      exact (injective_fderiv_radialScale (crossScale_pos t).1 (crossScale_pos t).2 _).comp
        (shrinkMotion.symm.injective_fderiv 1 w))
    (fun t ht w => by
      rw [crossPoint_of_le ht, norm_one, mul_one, ← shrinkMotion_one]
      exact shrinkMotion.right_inv 1 w)
    (fun t ht => by
      funext w
      rw [crossPoint_of_ge ht, crossPoint_of_ge (t := 1) (by norm_num)])
    ⟨2, fun t w hw => by rw [shrinkMotion_symm_of_ge hw, radialScale_of_ge _ hw]⟩

theorem crossScale_of_le {t : ℝ} {v : ℂ} (h : ‖v‖ ≤ 27 / 25) :
    crossScale t v = ‖crossPoint t‖ • v := by
  show radialScale _ (shrinkMotion.symm 1 v) = _
  rw [shrinkMotion_symm_of_le h, radialScale_of_le (by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith), smul_smul]
  congr 1
  ring

theorem crossScale_of_ge (t : ℝ) {v : ℂ} (h : 2 ≤ ‖v‖) : crossScale t v = v := by
  show radialScale _ (shrinkMotion.symm 1 v) = _
  rw [shrinkMotion_symm_of_ge h, radialScale_of_ge _ h]

/-- The turn back about `c`. -/
def crossCounter (c : ℂ) : PlaneMotion :=
  rotMotion c (1 / 16) (81 / 400) (by norm_num) (fun t => -(crossAngle t / Real.pi))
    (contDiff_crossAngle.div_const _).neg
    (fun t ht => by rw [crossAngle_of_le ht, zero_div, neg_zero])
    (fun t ht => by rw [crossAngle_of_ge ht, crossAngle_of_ge (t := 1) (by norm_num)])

/-- The turn of the axis. -/
def crossTurn : PlaneMotion :=
  rotMotion 0 (9 / 4) 4 (by norm_num) (fun t => crossAngle t / Real.pi)
    (contDiff_crossAngle.div_const _)
    (fun t ht => by rw [crossAngle_of_le ht, zero_div])
    (fun t ht => by rw [crossAngle_of_ge ht, crossAngle_of_ge (t := 1) (by norm_num)])

/-- **The motion of a crossing** of the points `1` and `-1`. -/
def crossBase : PlaneMotion :=
  (((crossCounter 1).trans (crossCounter (-1))).trans crossTurn).trans crossScale

theorem crossBase_apply (t : ℝ) (v : ℂ) :
    crossBase t v = crossScale t (crossTurn t (crossCounter (-1) t (crossCounter 1 t v))) :=
  rfl

theorem crossBase_of_le_norm (t : ℝ) {v : ℂ} (h : 2 ≤ ‖v‖) : crossBase t v = v := by
  have hc : ∀ c : ℂ, ‖c‖ = 1 → crossCounter c t v = v := fun c hc => by
    refine rotation_of_ge (by norm_num) _ ?_
    have := norm_sub_norm_le v c
    nlinarith
  have hT : crossTurn t v = v := rotation_of_ge (by norm_num) _ (by rw [sub_zero]; nlinarith)
  rw [crossBase_apply, hc 1 norm_one, hc (-1) (by rw [norm_neg, norm_one]), hT,
    crossScale_of_ge t h]

/-- **Near each of the two points** the motion is a translation and a positive scaling. -/
theorem eventually_crossBase {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ∀ᶠ v in 𝓝 (ε : ℂ), ∀ t,
      crossBase t v = (ε : ℂ) * crossPoint t + ‖crossPoint t‖ • (v - ε) := by
  filter_upwards [Metric.ball_mem_nhds (ε : ℂ) (show (0 : ℝ) < 1 / 50 by norm_num)] with v hv t
  rw [Metric.mem_ball, dist_eq_norm] at hv
  set α := crossAngle t
  set e := Complex.exp ((-α : ℝ) * Complex.I)
  have hnε : ‖(ε : ℂ)‖ = 1 := by rcases hε with rfl | rfl <;> simp
  set v' := (ε : ℂ) + e * (v - ε) with hv'
  have hve : ‖v' - ε‖ < 1 / 50 := by
    rw [hv', add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hv
  have hrot : ∀ {w : ℂ}, ‖w - ε‖ < 1 / 50 → crossCounter (ε : ℂ) t w = ε + e * (w - ε) := by
    intro w hw
    show Surface.PlanarHalfTwist.rotation (ε : ℂ) _ _ (-(α / Real.pi), w) = _
    rw [rotation_of_le (by norm_num) _ (by nlinarith [norm_nonneg (w - (ε : ℂ))]),
      show Real.pi * -(α / Real.pi) = -α by field_simp]
  have hoff : ∀ {w : ℂ}, ‖w - ε‖ < 1 / 50 → crossCounter (-(ε : ℂ)) t w = w := by
    intro w hw
    refine rotation_of_ge (by norm_num) _ ?_
    have h2 : 2 - 1 / 50 ≤ ‖w - -(ε : ℂ)‖ := by
      have h := norm_sub_norm_le ((2 : ℂ) * ε) (-(w - ε))
      rw [norm_mul, hnε, norm_neg, show (2 : ℂ) * ε - -(w - ε) = w - -(ε : ℂ) by ring] at h
      norm_num at h
      rw [sub_neg_eq_add]
      linarith
    nlinarith
  have hin : crossCounter (-1) t (crossCounter 1 t v) = v' := by
    rcases hε with rfl | rfl
    · have hb : crossCounter 1 t v = v' := by simpa [hv'] using hrot hv
      rw [hb]
      simpa using hoff hve
    · have ha : crossCounter 1 t v = v := by simpa using hoff hv
      rw [ha]
      simpa [hv'] using hrot hv
  have hT : crossTurn t v' = Complex.exp ((α : ℝ) * Complex.I) * ε + (v - ε) := by
    show Surface.PlanarHalfTwist.rotation 0 _ _ (α / Real.pi, v') = _
    have hn : ‖v'‖ ≤ 3 / 2 := by
      have := norm_le_norm_sub_add v' (ε : ℂ)
      linarith
    rw [rotation_of_le (by norm_num) _ (by rw [sub_zero]; nlinarith [norm_nonneg v']),
      show Real.pi * (α / Real.pi) = α by field_simp, zero_add, sub_zero, hv', mul_add,
      ← mul_assoc, ← Complex.exp_add]
    simp
  rw [crossBase_apply, hin, hT, crossScale_of_le (by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hnε]
    linarith)]
  conv_rhs => rw [← norm_mul_exp_crossAngle t]
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_norm]
  simp only [Complex.real_smul]
  ring

end BordismPresentation.ModularFunctor

end
