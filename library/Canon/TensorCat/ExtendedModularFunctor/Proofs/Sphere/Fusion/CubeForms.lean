/-
The two maps of a fusion about the glued strands.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.AxisCoord
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.LeftCube
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.RightBall
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.TurnHeight

/-!
# The two maps about the glued strands

In the cubes of the two balls continued up to the height `2` the strands to be glued are the
lines over `3 / 4` and `1 / 4`, the second after a turn.  About them the two maps are, slice by
slice, linear, and do not depend on the width of the stretched collar.

## Main definitions

* `BordismPresentation.ModularFunctor.straightCoord`: linear coordinates about a vertical line.
* `BordismPresentation.ModularFunctor.FusionShape.leftAxis`, `rightAxis`, `turnTarget`: the images
  of the strands with their coordinates.
* `BordismPresentation.ModularFunctor.FusionShape.turnCoord`: coordinates about the turn.

## Main results

* `BordismPresentation.ModularFunctor.FusionShape.leftCube_axis`.
* `BordismPresentation.ModularFunctor.FusionShape.Lens.rightMap_straight`, `eventually_turn`.
-/

open scoped ContDiff Topology
open Set Filter Function RibbonGraphB

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- Coordinates about the vertical line over `y₀`, linear in each slice. -/
def straightCoord (y₀ : ℝ) (α β γ : ℝ → ℝ) (p : ℂ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 - α p.2 * p.1.im, y₀ + β p.2 * p.1.re, γ p.2)

@[simp]
theorem straightCoord_zero (y₀ : ℝ) (α β γ : ℝ → ℝ) (t : ℝ) :
    straightCoord y₀ α β γ (0, t) = (1 / 2, y₀, γ t) := by
  simp [straightCoord]

theorem contDiff_straightCoord {y₀ : ℝ} {α β γ : ℝ → ℝ} (hα : ContDiff ℝ ∞ α)
    (hβ : ContDiff ℝ ∞ β) (hγ : ContDiff ℝ ∞ γ) : ContDiff ℝ ∞ (straightCoord y₀ α β γ) :=
  (contDiff_const.sub
    ((hα.comp contDiff_snd).mul (Complex.imCLM.contDiff.comp contDiff_fst))).prodMk
    ((contDiff_const.add ((hβ.comp contDiff_snd).mul
      (Complex.reCLM.contDiff.comp contDiff_fst))).prodMk (hγ.comp contDiff_snd))

/-- **Linear coordinates about a vertical line** are coordinates about a vertical ribbon. -/
theorem axisCoord_straightCoord {y₀ : ℝ} {α β γ : ℝ → ℝ} (hα : ContDiff ℝ ∞ α)
    (hβ : ContDiff ℝ ∞ β) (hγ : ContDiff ℝ ∞ γ) {t k s : ℝ} (ha : 0 < α t) (hb : β t ≠ 0)
    (hk : 0 < k) (hs : s ≠ 0) (hd : HasDerivAt γ (k * s) t) :
    AxisCoord (straightCoord y₀ α β γ) t ((0 : ℝ), (0 : ℝ), s) := by
  have hf : ∀ (w : ℂ) (e : ℝ), fderiv ℝ (straightCoord y₀ α β γ) (0, t) (w, e) =
      (-(α t * w.im), β t * w.re, e * (k * s)) := fun w e => by
    have h1 : HasFDerivAt (fun p : ℂ × ℝ => p.1.im)
        (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) ((0 : ℂ), t) :=
      Complex.imCLM.hasFDerivAt.comp _ hasFDerivAt_fst
    have h2 : HasFDerivAt (fun p : ℂ × ℝ => p.1.re)
        (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) ((0 : ℂ), t) :=
      Complex.reCLM.hasFDerivAt.comp _ hasFDerivAt_fst
    have hs' : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → HasFDerivAt (fun p : ℂ × ℝ => f p.2)
        ((fderiv ℝ f t).comp (ContinuousLinearMap.snd ℝ ℂ ℝ)) ((0 : ℂ), t) := fun hf =>
      ((hf.differentiable (by simp) t).hasFDerivAt).comp ((0 : ℂ), t) hasFDerivAt_snd
    have h : HasFDerivAt (straightCoord y₀ α β γ) _ ((0 : ℂ), t) :=
      (((hs' hα).mul h1).const_sub (1 / 2)).prodMk
        (((((hs' hβ).mul h2).const_add y₀)).prodMk
          (hd.hasFDerivAt.comp ((0 : ℂ), t) hasFDerivAt_snd))
    rw [h.fderiv]
    simp
  refine ⟨Eventually.of_forall fun p => (contDiff_straightCoord hα hβ hγ).contDiffAt, ?_,
    ⟨k, hk, ?_⟩, ⟨α t, ha, ?_⟩⟩
  · refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    obtain ⟨w, e⟩ := p
    rw [hf] at hp
    simp only [Prod.mk_eq_zero, neg_eq_zero, mul_eq_zero, ha.ne', hb, hk.ne', hs, or_self,
      or_false, false_or] at hp
    obtain ⟨h1, h2, h3⟩ := hp
    exact Prod.ext (Complex.ext h2 h1) h3
  · rw [hf]
    simp
  · rw [hf]
    simp

namespace FusionShape

variable (σ : FusionShape) {δ : ℝ}

/-- The half width along the row about the strand of the left ball. -/
def axisWidth (H : ℝ) : ℝ :=
  σ.left + (σ.wE - σ.left) * leftStep H

/-- The image of the strand of the left ball with its coordinates. -/
def leftAxis : ℂ × ℝ → ℝ × ℝ × ℝ :=
  straightCoord (3 / 4) (fun H => σ.leftFactor H / 8) (fun H => σ.leftFactor H * σ.axisWidth H)
    seamHeight

/-- Stretching the collar does not change the progress of the left map. -/
theorem leftStep_topShift (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (t : ℝ) :
    leftStep (topShift δ t) = leftStep t := by
  rcases le_or_gt t (1 - 3 * δ / 4) with h | h
  · rw [topShift_of_le hδ h]
  · have hle : t ≤ topShift δ t := (le_shiftUp t).1
    rw [leftStep_of_ge (by linarith : 14 / 25 ≤ t), leftStep_of_ge (by linarith)]

/-- **About the strand** the left map is linear in each slice. -/
theorem leftCube_axis (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) {w : ℂ} (hw : ‖w‖ ≤ 1 / 60) {t H : ℝ}
    (ht : topShift δ t = H) :
    σ.leftCube δ (1 / 2 - w.im, 3 / 4 + σ.left * w.re, t) = σ.leftAxis (w, H) := by
  have hre := (Complex.abs_re_le_norm w).trans hw
  have him := (Complex.abs_im_le_norm w).trans hw
  have hy : |σ.left * w.re| ≤ σ.left := by
    rw [abs_mul, abs_of_pos σ.left_mem.1]
    exact mul_le_of_le_one_right σ.left_mem.1.le (by linarith)
  have hx : |1 / 2 - w.im - 1 / 2| ≤ 1 := by
    rw [sub_sub_cancel_left, abs_neg]
    linarith
  have hsq : squashMap (3 / 4) (1 / 2 - w.im, 3 / 4 + σ.left * w.re, t) =
      (1 / 2 - w.im / 8, 3 / 4 + σ.left * w.re, t) := by
    rw [squashMap_of_abs_le hx,
      squashFactor_of_near (by rw [add_sub_cancel_left]; exact hy.trans σ.left_mem.2)]
    refine Prod.ext ?_ rfl
    ring
  have hwin : rowWindow (1 / 2 - w.im / 8) = 1 := rowWindow_of_near (by
    rw [sub_sub_cancel_left, abs_neg, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
    linarith)
  have hwid : σ.spreadWidth (1 / 2 - w.im / 8, 3 / 4 + σ.left * w.re, t) = σ.axisWidth t := by
    simp only [spreadWidth, axisWidth, hwin, mul_one]
  rw [σ.leftCube_core (δ := δ) (p := (1 / 2 - w.im, 3 / 4 + σ.left * w.re, t))
    (by rw [add_sub_cancel_left]; exact hy) hx ?_, hsq, hwid, ht]
  · have e : σ.leftFactor H = σ.leftFactor t ∧ σ.axisWidth H = σ.axisWidth t := by
      simp only [leftFactor, axisWidth, ← ht, leftStep_topShift hδ hδ']
      exact ⟨trivial, trivial⟩
    simp only [leftAxis, straightCoord, e.1, e.2]
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> dsimp only
    · ring
    · field_simp [σ.left_mem.1.ne']
      ring
  · rw [hsq, spreadMap, hwid, add_sub_cancel_left,
      kink_of_le σ.left_mem.1 σ.left_lt_quarter (by rwa [Real.norm_eq_abs]), smul_eq_mul,
      ← mul_assoc, div_mul_cancel₀ _ σ.left_mem.1.ne']
    refine le_trans ?_ hw
    have haw : σ.axisWidth t / σ.wE ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨h1, h2⟩ := hwid ▸ σ.spreadWidth_mem (1 / 2 - w.im / 8, 3 / 4 + σ.left * w.re, t)
      exact ⟨div_nonneg (σ.left_mem.1.le.trans h1) σ.wE_pos.le, (div_le_one σ.wE_pos).2 h2⟩
    rw [show σ.ell (1 / 2 - w.im / 8, 3 / 4 + σ.axisWidth t * w.re, t) =
        ⟨σ.axisWidth t / σ.wE * w.re, w.im⟩ by
      apply Complex.ext
      · simp [ell]
        ring
      · simp [ell]
        ring, Complex.norm_def, Complex.norm_def]
    refine Real.sqrt_le_sqrt ?_
    simp only [Complex.normSq_apply]
    nlinarith [mul_le_of_le_one_left (mul_self_nonneg w.re) haw.2, haw.1, haw.2,
      mul_self_nonneg w.re,
      mul_le_mul_of_nonneg_left haw.2 (mul_nonneg haw.1 (mul_self_nonneg w.re))]

/-- Coordinates about the straight part of the strand of the right ball. -/
def straightSource : ℂ × ℝ → ℝ × ℝ × ℝ :=
  straightCoord (1 / 4) (fun _ => 1) (fun H => σ.bandWidth (strandHeight H)) id

/-- The image of the straight part with its coordinates: it runs downwards. -/
def rightAxis : ℂ × ℝ → ℝ × ℝ × ℝ :=
  straightCoord (3 / 4) (fun H => σ.rightFactor (strandHeight H) / 8)
    (fun H => -(σ.wE * σ.rightFactor (strandHeight H))) strandHeight

/-- Coordinates about the turn of the strand of the right ball. -/
def turnCoord (p : ℂ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 - p.1.im / (8 * squashFactor (1 / 4) (σ.band (p.1.re, p.2)).1),
    σ.band (p.1.re, p.2))

/-- The image of the turn with its coordinates. -/
def turnTarget : ℂ × ℝ → ℝ × ℝ × ℝ :=
  straightCoord (3 / 4) (fun Z => σ.rightFactor Z / 8) (fun Z => σ.wE * σ.rightFactor Z) id

theorem contDiff_turnCoord : ContDiff ℝ ∞ σ.turnCoord := by
  have hb : ContDiff ℝ ∞ fun p : ℂ × ℝ => σ.band (p.1.re, p.2) :=
    σ.contDiff_band.comp ((Complex.reCLM.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  exact (contDiff_const.sub ((Complex.imCLM.contDiff.comp contDiff_fst).div
    (contDiff_const.mul ((contDiff_squashFactor _).comp hb.fst)) fun p =>
      mul_ne_zero (by norm_num)
        (lt_of_lt_of_le (by norm_num) (squashFactor_mem _ _).1).ne')).prodMk hb

/-- **The coordinates about the turn** run along the strand. -/
theorem axisCoord_turnCoord (Z : ℝ) :
    AxisCoord σ.turnCoord Z
      ((0 : ℝ), deriv (fun z => σ.band ((0 : ℝ), z)) Z) := by
  obtain ⟨e, he⟩ := σ.exists_hasStrictFDerivAt_band Z
  set c := (8 * squashFactor (1 / 4) (σ.band ((0 : ℝ), Z)).1)⁻¹ with hc
  have hc0 : 0 < c := by
    have := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 8)
      (squashFactor_mem (1 / 4) (σ.band ((0 : ℝ), Z)).1).1
    positivity
  have hdz : HasDerivAt (fun z => σ.band ((0 : ℝ), z)) (e ((0 : ℝ), (1 : ℝ))) Z :=
    he.hasFDerivAt.comp_hasDerivAt (f := fun z : ℝ => ((0 : ℝ), z)) Z
      ((hasDerivAt_const Z (0 : ℝ)).prodMk (hasDerivAt_id Z))
  have hf : ∀ (w : ℂ) (r : ℝ),
      fderiv ℝ σ.turnCoord (0, Z) (w, r) = (-(c * w.im), e (w.re, r)) := fun w r => by
    have hL : HasFDerivAt (fun p : ℂ × ℝ => (p.1.re, p.2))
        ((Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).prod
          (ContinuousLinearMap.snd ℝ ℂ ℝ)) ((0 : ℂ), Z) :=
      (Complex.reCLM.hasFDerivAt.comp _ hasFDerivAt_fst).prodMk hasFDerivAt_snd
    have hb : HasFDerivAt (fun p : ℂ × ℝ => σ.band (p.1.re, p.2))
        ((e : ℝ × ℝ →L[ℝ] ℝ × ℝ).comp ((Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).prod
          (ContinuousLinearMap.snd ℝ ℂ ℝ))) ((0 : ℂ), Z) := by
      refine HasFDerivAt.comp (g := σ.band) ((0 : ℂ), Z) ?_ hL
      simpa using he.hasFDerivAt
    have hi : HasFDerivAt (fun p : ℂ × ℝ => p.1.im)
        (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) ((0 : ℂ), Z) :=
      Complex.imCLM.hasFDerivAt.comp _ hasFDerivAt_fst
    have hg : DifferentiableAt ℝ
        (fun p : ℂ × ℝ => (8 * squashFactor (1 / 4) (σ.band (p.1.re, p.2)).1)⁻¹) ((0 : ℂ), Z) := by
      refine DifferentiableAt.inv ((((contDiff_squashFactor _).differentiable (by simp) _).comp _
        hb.differentiableAt.fst).const_mul _) (mul_ne_zero (by norm_num) ?_)
      exact (lt_of_lt_of_le (by norm_num) (squashFactor_mem _ _).1).ne'
    have h : HasFDerivAt σ.turnCoord _ ((0 : ℂ), Z) :=
      ((hi.mul hg.hasFDerivAt).const_sub (1 / 2)).prodMk hb
    rw [h.fderiv]
    simp [hc, mul_comm]
  refine ⟨Eventually.of_forall fun p => σ.contDiff_turnCoord.contDiffAt, ?_, ⟨1, one_pos, ?_⟩,
    ⟨c, hc0, ?_⟩⟩
  · refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    obtain ⟨w, r⟩ := p
    rw [hf] at hp
    obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 hp
    obtain ⟨h2, h3⟩ := Prod.mk_eq_zero.1 (e.map_eq_zero_iff.1 h2)
    exact Prod.ext (Complex.ext h2 ((mul_eq_zero.1 (neg_eq_zero.1 h1)).resolve_left hc0.ne')) h3
  · rw [hf, hdz.deriv]
    simp
  · rw [hf]
    simp
    exact map_zero e

namespace Lens

variable {σ} (L : σ.Lens)

/-- The band has room about the strand. -/
theorem eventually_room (Z : ℝ) :
    ∀ᶠ p in 𝓝 ((0 : ℂ), Z), |p.1.re| < σ.bandHalf L.eps p.2 ∧ |p.1.im / 8| < L.depth ∧
      ‖p.1‖ < 1 / 60 := by
  have hr : Continuous fun p : ℂ × ℝ => |p.1.re| :=
    (Complex.continuous_re.comp continuous_fst).abs
  have hi : Continuous fun p : ℂ × ℝ => |p.1.im / 8| :=
    ((Complex.continuous_im.comp continuous_fst).div_const 8).abs
  refine ((isOpen_lt hr (σ.continuous_bandHalf.comp continuous_snd)).eventually_mem ?_).and
    (((isOpen_lt hi continuous_const).eventually_mem ?_).and
      ((isOpen_lt continuous_fst.norm continuous_const).eventually_mem ?_))
  · simpa using (σ.bandHalf_mem L.eps_mem Z).1
  · simpa using L.depth_pos
  · simp

/-- **In the straight part** of the strand the right map is linear in each slice. -/
theorem rightMap_straight (hδ : 0 < δ) {w : ℂ} {t H : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hs : topShift δ t = H) (hp : bandParam (strandHeight H) ≤ 1 / 3)
    (hu : |w.re| ≤ σ.bandHalf L.eps (strandHeight H)) (hξ : |w.im / 8| ≤ L.depth)
    (hn : ‖w‖ ≤ 1 / 60) :
    L.rightMap δ (cubeSpace (1 / 2 - w.im,
      1 / 4 + σ.bandWidth (strandHeight H) * w.re, t)) = cubeSpace (σ.rightAxis (w, H)) := by
  have hre := (Complex.abs_re_le_norm w).trans hn
  have him := (Complex.abs_im_le_norm w).trans hn
  have hw := σ.bandWidth_pos (strandHeight H)
  have hy : |1 / 4 + σ.bandWidth (strandHeight H) * w.re - 1 / 4| ≤ 1 / 16 := by
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hw]
    nlinarith [(σ.bandWidth_mem (strandHeight H)).2, σ.wE_mem.2, abs_nonneg w.re]
  have hx : |1 / 2 - w.im - 1 / 2| ≤ 1 := by
    rw [sub_sub_cancel_left, abs_neg]
    linarith
  have hq : raiseCube δ (1 / 2 - w.im, 1 / 4 + σ.bandWidth (strandHeight H) * w.re, t) =
      (1 / 2 + -(w.im / 8), (σ.band (-w.re, strandHeight H)).1,
        (σ.band (-w.re, strandHeight H)).2) := by
    rw [raiseCube_core hy hx, σ.band_of_param_le hp, bandParam_strandHeight, hs]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  have hZ : strandHeight H ∈ Icc (37 / 64 : ℝ) 1 := by
    have h2 : H ≤ 2 := by
      rw [← hs, ← topShift_one hδ]
      exact (strictMono_topShift hδ).monotone ht.2
    refine ⟨strandHeight_two ▸ strictAnti_strandHeight.antitone h2, le_of_lt ?_⟩
    refine strictMono_bandParam.lt_iff_lt.1 (hp.trans_lt ?_)
    rw [bandParam_of_ge (by norm_num)]
    norm_num
  rw [L.rightMap_of_band (δ := δ)
    (p := (1 / 2 - w.im, 1 / 4 + σ.bandWidth (strandHeight H) * w.re, t)) ht.1 hq hZ
    (by rwa [abs_neg]) (by rwa [abs_neg]) ?_]
  · refine congrArg cubeSpace ?_
    simp only [rightAxis, straightCoord]
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> dsimp only <;> ring
  · refine le_of_eq_of_le ?_ hn
    rw [Complex.norm_def, Complex.norm_def]
    simp [Complex.normSq_apply]
    ring_nf

/-- **About the straight part** of the strand the right map is linear in each slice. -/
theorem eventually_straight (hδ : 0 < δ) {H₀ : ℝ}
    (hH : bandParam (strandHeight H₀) < 1 / 3) :
    ∀ᶠ p in 𝓝 ((0 : ℂ), H₀), ∀ t ∈ Ioc (0 : ℝ) 1, topShift δ t = p.2 →
      L.rightMap δ (cubeSpace (1 / 2 - p.1.im,
          1 / 4 + σ.bandWidth (strandHeight p.2) * p.1.re, t)) = cubeSpace (σ.rightAxis p) := by
  have hh : Continuous fun p : ℂ × ℝ => strandHeight p.2 :=
    contDiff_strandHeight.continuous.comp continuous_snd
  filter_upwards [((continuous_fst.prodMk hh).tendsto ((0 : ℂ), H₀)).eventually
      (L.eventually_room (strandHeight H₀)),
    ((contDiff_bandParam.continuous.comp hh).continuousAt.eventually_lt continuousAt_const hH :
      ∀ᶠ p in 𝓝 ((0 : ℂ), H₀), bandParam (strandHeight p.2) < 1 / 3)]
    with p ⟨hu, hξ, hn⟩ hp t ht hs
  exact L.rightMap_straight hδ (w := p.1) ht hs hp.le hu.le hξ.le hn.le

/-- **About the turn** the right map is linear in each slice. -/
theorem eventually_turn (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) {Z₀ : ℝ}
    (hZ : Z₀ ∈ Ioo (37 / 64 : ℝ) 1) (hlow : (σ.band ((0 : ℝ), Z₀)).2 ∈ Ioo (0 : ℝ) (3 / 4)) :
    ∀ᶠ p in 𝓝 ((0 : ℂ), Z₀),
      L.rightMap δ (cubeSpace (σ.turnCoord p)) = cubeSpace (σ.turnTarget p) := by
  have hb : Continuous fun p : ℂ × ℝ => (σ.band (p.1.re, p.2)).2 :=
    (σ.contDiff_band.continuous.comp
      ((Complex.continuous_re.comp continuous_fst).prodMk continuous_snd)).snd
  filter_upwards [L.eventually_room Z₀,
    (isOpen_Ioo.preimage continuous_snd).eventually_mem (x := ((0 : ℂ), Z₀)) hZ,
    (isOpen_Ioo.preimage hb).eventually_mem (x := ((0 : ℂ), Z₀)) (by simpa using hlow)]
    with p ⟨hu, hξ, hn⟩ hp hz
  have hsq := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 8)
    (squashFactor_mem (1 / 4) (σ.band (p.1.re, p.2)).1).1
  have him := (Complex.abs_im_le_norm p.1).trans hn.le
  have hx : |(σ.turnCoord p).1 - 1 / 2| ≤ 1 := by
    simp only [turnCoord, sub_sub_cancel_left, abs_neg, abs_div, abs_mul,
      abs_of_pos hsq, abs_of_nonneg (show (0 : ℝ) ≤ 8 by norm_num)]
    rw [div_le_one (by positivity)]
    linarith [(squashFactor_mem (1 / 4) (σ.band (p.1.re, p.2)).1).1]
  have hq : raiseCube δ (σ.turnCoord p) =
      (1 / 2 + -(p.1.im / 8), (σ.band (p.1.re, p.2)).1, (σ.band (p.1.re, p.2)).2) := by
    rw [raiseCube_of_low hδ hδ' (show (σ.turnCoord p).2.2 ≤ 3 / 4 from hz.2.le),
      squashMap_of_abs_le hx]
    refine Prod.ext ?_ rfl
    simp only [turnCoord]
    generalize squashFactor (1 / 4) (σ.band (p.1.re, p.2)).1 = c at hsq
    field_simp
    ring
  rw [L.rightMap_of_band (δ := δ) (p := σ.turnCoord p) hz.1 hq (Ioo_subset_Icc_self hp) hu.le
    (by rw [abs_neg]; exact hξ.le) ?_]
  · refine congrArg cubeSpace ?_
    simp only [turnTarget, straightCoord, id]
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> dsimp only <;> ring
  · refine le_of_eq_of_le ?_ hn.le
    rw [Complex.norm_def, Complex.norm_def]
    simp [Complex.normSq_apply]
    ring_nf

end Lens

end FusionShape

end BordismPresentation.ModularFunctor

end
