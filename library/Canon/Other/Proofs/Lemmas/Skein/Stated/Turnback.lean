import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Skein.Stated.HalfPlane
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# An arc and a circle which differ by a turnback

Over the half plane the circle that completes the turnback model and a U-shaped arc with both
ends on the edge agree where `x₀ ≥ 1`; below that the arc consists of the two strands.
-/

noncomputable section

open Set Real
open scoped Manifold ContDiff Topology

namespace Canon.Skein

lemma contDiff_turnWidth : ContDiff ℝ ∞ turnWidth :=
  ((contDiff_const.mul (smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).div_const 2))).sub contDiff_const).div_const 4

lemma monotone_turnWidth : Monotone turnWidth := fun v w h => by
  have := smoothTransition.monotone (show (v + 1) / 2 ≤ (w + 1) / 2 by linarith)
  simp only [turnWidth]
  linarith

lemma abs_turnWidth_le (v : ℝ) : |turnWidth v| ≤ 1 / 4 := by
  rw [turnWidth, abs_le]
  constructor <;> linarith [smoothTransition.nonneg ((v + 1) / 2),
    smoothTransition.le_one ((v + 1) / 2)]

lemma turnWidth_zero : turnWidth 0 = 0 := by
  have h : smoothTransition (1 / 2) = 1 / 2 := by
    rw [smoothTransition, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    field_simp
    ring
  rw [turnWidth, show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num, h]
  norm_num

lemma turnWidth_neg {v : ℝ} (hv : v < 0) : turnWidth v < 0 := by
  have := smoothTransition_lt_half (show (v + 1) / 2 < 1 / 2 by linarith)
  simp only [turnWidth]
  linarith

lemma turnWidth_pos {v : ℝ} (hv : 0 < v) : 0 < turnWidth v := by
  have h : smoothTransition (1 - (v + 1) / 2) = 1 - smoothTransition ((v + 1) / 2) := by
    have hd := (smoothTransition.pos_denom ((v + 1) / 2)).ne'
    rw [smoothTransition, smoothTransition, sub_sub_cancel,
      add_comm (expNegInvGlue (1 - (v + 1) / 2)), eq_sub_iff_add_eq, ← add_div, add_comm,
      div_self hd]
  have := smoothTransition_lt_half (show 1 - (v + 1) / 2 < 1 / 2 by linarith)
  simp only [turnWidth]
  linarith

lemma hasDerivAt_turnWidth_zero : HasDerivAt turnWidth (1 / 2) 0 := by
  have h : HasDerivAt smoothTransition 2 ((0 + 1) / 2) := by
    rw [show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num]
    exact smoothTransition_hasDerivAt_half
  have h' := (((h.comp 0 (((hasDerivAt_id' (0 : ℝ)).add_const 1).div_const 2)).const_mul
    2).sub_const 1).div_const 4
  exact h'.congr_deriv (by norm_num)

/-- The second coordinate of the circle and of the arc at the angle `θ`. -/
def turnY (θ : ℝ) : ℝ := turnWidth (2 * sin θ)

lemma contDiff_turnY : ContDiff ℝ ∞ turnY :=
  contDiff_turnWidth.comp (contDiff_const.mul contDiff_sin)

lemma hasDerivAt_turnY {θ : ℝ} (h : sin θ = 0) : HasDerivAt turnY (cos θ) θ := by
  have h0 : HasDerivAt turnWidth (1 / 2) (2 * sin θ) := by
    rw [h, mul_zero]
    exact hasDerivAt_turnWidth_zero
  exact (h0.comp θ ((hasDerivAt_sin θ).const_mul 2)).congr_deriv (by ring)

/-- The pull of the arc towards the edge. -/
def pull (θ : ℝ) : ℝ :=
  (1 - cos (π / 6) / 2) *
    (smoothTransition (3 / 2 - 3 * θ / π) + smoothTransition (3 * θ / π - 9 / 2))

lemma pull_coeff_pos : 0 < 1 - cos (π / 6) / 2 := by linarith [cos_le_one (π / 6)]

/-- The first coordinate of the arc at the angle `θ`. -/
def arcX (θ : ℝ) : ℝ := 1 - cos θ / 2 - pull θ

lemma contDiff_arcX : ContDiff ℝ ∞ arcX :=
  (contDiff_const.sub (contDiff_cos.div_const 2)).sub (contDiff_const.mul
    ((smoothTransition.contDiff.comp
      (contDiff_const.sub ((contDiff_const.mul contDiff_id).div_const π))).add
    (smoothTransition.contDiff.comp
      (((contDiff_const.mul contDiff_id).div_const π).sub contDiff_const))))

lemma pull_eq_zero {θ : ℝ} (h : π / 2 ≤ θ) (h' : θ ≤ 3 * π / 2) : pull θ = 0 := by
  have e1 : 3 / 2 ≤ 3 * θ / π := by
    rw [le_div_iff₀ pi_pos]
    linarith
  have e2 : 3 * θ / π ≤ 9 / 2 := by
    rw [div_le_iff₀ pi_pos]
    linarith
  rw [pull, smoothTransition.zero_of_nonpos (by linarith),
    smoothTransition.zero_of_nonpos (by linarith), add_zero, mul_zero]

lemma hasDerivAt_arcX (θ : ℝ) : HasDerivAt arcX (sin θ / 2 + (1 - cos (π / 6) / 2) * (3 / π) *
    (deriv smoothTransition (3 / 2 - 3 * θ / π) - deriv smoothTransition (3 * θ / π - 9 / 2)))
    θ := by
  have hs : ∀ x, HasDerivAt smoothTransition (deriv smoothTransition x) x := fun x =>
    ((smoothTransition.contDiff (n := 1)).differentiable (by simp) x).hasDerivAt
  have h1 := (hs (3 / 2 - 3 * θ / π)).comp θ
    ((((hasDerivAt_id' θ).const_mul 3).div_const π).const_sub (3 / 2))
  have h2 := (hs (3 * θ / π - 9 / 2)).comp θ
    ((((hasDerivAt_id' θ).const_mul 3).div_const π).sub_const (9 / 2))
  have h := (((hasDerivAt_cos θ).div_const 2).const_sub 1).sub
    ((h1.add h2).const_mul (1 - cos (π / 6) / 2))
  exact h.congr_deriv (by ring)

lemma deriv_arcX_pos {θ : ℝ} (h : 0 < θ) (h' : θ < π) : 0 < deriv arcX θ := by
  have hb : 3 * θ / π - 9 / 2 ≤ 0 := by
    rw [sub_nonpos, div_le_iff₀ pi_pos]
    linarith
  rw [(hasDerivAt_arcX θ).deriv, deriv_smoothTransition_eq_zero (.inl hb), sub_zero]
  exact lt_add_of_lt_of_nonneg (half_pos (sin_pos_of_pos_of_lt_pi h h'))
    (mul_nonneg (mul_nonneg pull_coeff_pos.le (by positivity))
      smoothTransition.monotone.deriv_nonneg)

lemma deriv_arcX_neg {θ : ℝ} (h : π < θ) (h' : θ < 2 * π) : deriv arcX θ < 0 := by
  have ha : 3 / 2 - 3 * θ / π ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ pi_pos]
    linarith
  rw [(hasDerivAt_arcX θ).deriv, deriv_smoothTransition_eq_zero (.inl ha), zero_sub]
  have hs : sin θ < 0 := by
    have := sin_pos_of_pos_of_lt_pi (sub_pos.2 h) (show θ - π < π by linarith)
    rw [sin_sub_pi] at this
    linarith
  nlinarith [mul_nonneg (mul_nonneg pull_coeff_pos.le (div_nonneg zero_le_three pi_pos.le))
    (smoothTransition.monotone.deriv_nonneg (x := 3 * θ / π - 9 / 2))]

lemma strictMonoOn_arcX : StrictMonoOn arcX (Icc (π / 6) π) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_arcX.continuous.continuousOn fun x hx => by
    rw [interior_Icc] at hx
    exact deriv_arcX_pos (by linarith [hx.1, pi_pos]) hx.2

lemma strictAntiOn_arcX : StrictAntiOn arcX (Icc π (11 * π / 6)) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _) contDiff_arcX.continuous.continuousOn fun x hx => by
    rw [interior_Icc] at hx
    exact deriv_arcX_neg hx.1 (by linarith [hx.2, pi_pos])

lemma arcX_start : arcX (π / 6) = 0 := by
  have e : 3 * (π / 6) / π = 1 / 2 := by field_simp; ring
  rw [arcX, pull, e, smoothTransition.one_of_one_le (by norm_num),
    smoothTransition.zero_of_nonpos (by norm_num)]
  ring

lemma cos_end : cos (11 * π / 6) = cos (π / 6) := by
  rw [show 11 * π / 6 = 2 * π - π / 6 by ring, cos_two_pi_sub]

lemma arcX_end : arcX (11 * π / 6) = 0 := by
  have e : 3 * (11 * π / 6) / π = 11 / 2 := by field_simp; ring
  rw [arcX, pull, cos_end, e, smoothTransition.zero_of_nonpos (by norm_num),
    smoothTransition.one_of_one_le (by norm_num)]
  ring

lemma arcX_pos {θ : ℝ} (h : π / 6 < θ) (h' : θ < 11 * π / 6) : 0 < arcX θ := by
  have := pi_pos
  rcases le_total θ π with hθ | hθ
  · rw [← arcX_start]
    exact strictMonoOn_arcX ⟨le_rfl, by linarith⟩ ⟨h.le, hθ⟩ h
  · rw [← arcX_end]
    exact strictAntiOn_arcX ⟨hθ, h'.le⟩ ⟨by linarith, le_rfl⟩ h'

lemma arcX_nonneg {θ : ℝ} (h : π / 6 ≤ θ) (h' : θ ≤ 11 * π / 6) : 0 ≤ arcX θ := by
  rcases eq_or_lt_of_le h with rfl | h
  · exact arcX_start.ge
  rcases eq_or_lt_of_le h' with rfl | h'
  exacts [arcX_end.ge, (arcX_pos h h').le]

/-- The angle at the parameter `t` of the arc. -/
def arcAngle (t : ℝ) : ℝ := π / 6 + 5 * π / 3 * t

lemma arcAngle_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    π / 6 ≤ arcAngle t ∧ arcAngle t ≤ 11 * π / 6 := by
  simp only [arcAngle]
  constructor <;> nlinarith [pi_pos, ht.1, ht.2]

/-- The U-shaped arc. -/
def uBand (t : ℝ) : FramedPoint (EuclideanHalfSpace 2) :=
  verticalPoint (arcX (arcAngle t)) (turnY (arcAngle t)) (1 / 2 - turnY (arcAngle t) / 2) (1 / 2)

lemma turnY_start : turnY (π / 6) = 1 / 4 := by
  rw [turnY, sin_pi_div_six, turnWidth_of_ge (by norm_num)]

lemma turnY_end : turnY (11 * π / 6) = -(1 / 4) := by
  rw [turnY, show 11 * π / 6 = 2 * π - π / 6 by ring, sin_two_pi_sub, sin_pi_div_six,
    turnWidth_of_le (by norm_num)]

lemma arcAngle_zero : arcAngle 0 = π / 6 := by simp [arcAngle]

lemma arcAngle_one : arcAngle 1 = 11 * π / 6 := by simp [arcAngle]; ring

lemma isTangleBand_uBand :
    IsTangleBand (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => uBand) := by
  have hπ := pi_pos
  have hθ : ∀ t, HasDerivAt arcAngle (5 * π / 3) t := fun t =>
    ((hasDerivAt_id' t).const_mul (5 * π / 3) |>.const_add (π / 6)).congr_deriv (by ring)
  have hcd : ContDiff ℝ ∞ arcAngle := contDiff_const.add (contDiff_const.mul contDiff_id)
  have dx : ∀ t, deriv (fun t => arcX (arcAngle t)) t = deriv arcX (arcAngle t) * (5 * π / 3) :=
    fun t => ((((contDiff_arcX.differentiable (by simp)) _).hasDerivAt).comp t (hθ t)).deriv
  refine isTangleBand_single (by norm_num) (contDiff_arcX.comp hcd) (contDiff_turnY.comp hcd)
    (contDiff_const.sub ((contDiff_turnY.comp hcd).div_const 2)) (by rw [arcAngle_zero, arcX_start])
    (by rw [arcAngle_one, arcX_end]) (fun t ht => ?_) (fun t _ => ?_)
    (by rw [arcAngle_zero, arcAngle_one, turnY_start, turnY_end]; norm_num) ?_ ?_
    (fun t ht => ?_) (fun s hs t ht hx hy _ => ?_)
  · refine arcX_pos ?_ ?_ <;> simp only [arcAngle] <;> nlinarith [ht.1, ht.2]
  · have := abs_le.1 (abs_turnWidth_le (2 * sin (arcAngle t)))
    simp only [turnY]
    constructor <;> linarith
  · rw [dx, arcAngle_zero]
    exact mul_ne_zero (deriv_arcX_pos (by linarith) (by linarith)).ne' (by positivity)
  · rw [dx, arcAngle_one]
    exact mul_ne_zero (deriv_arcX_neg (by linarith) (by linarith)).ne (by positivity)
  · obtain ⟨h1, h2⟩ := arcAngle_mem ht
    rcases lt_trichotomy (arcAngle t) π with h | h | h
    · left
      rw [dx]
      exact mul_ne_zero (deriv_arcX_pos (by linarith) h).ne' (by positivity)
    · right
      have hd : HasDerivAt (fun t => turnY (arcAngle t)) (cos (arcAngle t) * (5 * π / 3)) t :=
        (hasDerivAt_turnY (by rw [h, sin_pi])).comp t (hθ t)
      rw [hd.deriv, h, cos_pi]
      exact mul_ne_zero (by norm_num) (by positivity)
    · left
      rw [dx]
      exact mul_ne_zero (deriv_arcX_neg h (by linarith)).ne (by positivity)
  · have sgn : ∀ u ∈ Icc (0 : ℝ) 1, (arcAngle u < π → 0 < turnY (arcAngle u)) ∧
        (π < arcAngle u → turnY (arcAngle u) < 0) ∧
        (arcAngle u = π → turnY (arcAngle u) = 0) := by
      intro u hu
      obtain ⟨h1, h2⟩ := arcAngle_mem hu
      refine ⟨fun h => turnWidth_pos (mul_pos two_pos
        (sin_pos_of_pos_of_lt_pi (by linarith) h)), fun h => turnWidth_neg ?_,
        fun h => by rw [turnY, h, sin_pi, mul_zero, turnWidth_zero]⟩
      have := sin_pos_of_pos_of_lt_pi (sub_pos.2 h) (show arcAngle u - π < π by linarith)
      rw [sin_sub_pi] at this
      linarith
    have key : arcAngle s = arcAngle t := by
      obtain ⟨s1, s2⟩ := arcAngle_mem hs
      obtain ⟨t1, t2⟩ := arcAngle_mem ht
      obtain ⟨ps, ns, zs⟩ := sgn s hs
      obtain ⟨pt, nt, zt⟩ := sgn t ht
      rcases lt_trichotomy (arcAngle s) π with h | h | h <;>
        rcases lt_trichotomy (arcAngle t) π with k | k | k
      · exact strictMonoOn_arcX.injOn ⟨s1, h.le⟩ ⟨t1, k.le⟩ hx
      · linarith [ps h, zt k]
      · linarith [ps h, nt k]
      · linarith [zs h, pt k]
      · rw [h, k]
      · linarith [zs h, nt k]
      · linarith [ns h, pt k]
      · linarith [ns h, zt k]
      · exact strictAntiOn_arcX.injOn ⟨h.le, s2⟩ ⟨k.le, t2⟩ hx
    simp only [arcAngle] at key
    exact mul_left_cancel₀ (show (5 * π / 3) ≠ 0 by positivity) (by linarith)

/-- The U-shaped arc with sign `ε` at its higher and `ε'` at its lower end. -/
def uStated (ε ε' : ℤˣ) : StatedTangle (EuclideanHalfSpace 2) where
  numLoops := 0
  numArcs := 1
  loop i := i.elim0
  arc _ := uBand
  isTangleBand := isTangleBand_uBand
  state p := cond p.2 ε ε'

/-- The circle that completes the turnback model. -/
def turnBand (t : ℝ) : FramedPoint (EuclideanHalfSpace 2) :=
  verticalPoint (1 - cos (2 * π * t) / 2) (turnY (2 * π * t)) (1 / 2 - turnY (2 * π * t) / 2)
    (1 / 2)

lemma isFramedLinkBand_turnBand : IsFramedLinkBand (fun _ : Fin 1 => turnBand) := by
  have hπ := pi_pos
  have hθ : ∀ t, HasDerivAt (fun t => 2 * π * t) (2 * π) t := fun t =>
    ((hasDerivAt_id' t).const_mul (2 * π)).congr_deriv (by ring)
  have hcd : ContDiff ℝ ∞ fun t : ℝ => 2 * π * t := contDiff_const.mul contDiff_id
  have hx : ContDiff ℝ ∞ fun t => 1 - cos (2 * π * t) / 2 :=
    contDiff_const.sub ((contDiff_cos.comp hcd).div_const 2)
  have hy : ContDiff ℝ ∞ fun t => turnY (2 * π * t) := contDiff_turnY.comp hcd
  have hz : ContDiff ℝ ∞ fun t => 1 / 2 - turnY (2 * π * t) / 2 :=
    contDiff_const.sub (hy.div_const 2)
  have x0 : ∀ t, 0 ≤ 1 - cos (2 * π * t) / 2 := fun t => by linarith [cos_le_one (2 * π * t)]
  have hb := contMDiffOn_verticalPoint (s := univ) (1 / 2) hx.contDiffOn hy.contDiffOn
    hz.contDiffOn fun t _ => x0 t
  refine ⟨fun _ => contMDiffOn_univ.1 hb, fun _ t => ?_, fun i j s t h => ?_, fun _ t => ?_⟩
  · simp only [turnBand, turnY]
    simp [mul_add, cos_add_two_pi, sin_add_two_pi]
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ⟨e0, e1⟩ := halfPlanePoint_inj (by simpa using x0 s) (by simpa using x0 t) h1
    have hc : cos (2 * π * s) = cos (2 * π * t) := by
      simp at e0
      linarith
    have hy' : turnY (2 * π * s) = turnY (2 * π * t) := by simpa using e1
    have hs : sin (2 * π * s) = sin (2 * π * t) := by
      have hsq : sin (2 * π * s) ^ 2 = sin (2 * π * t) ^ 2 := by
        rw [sin_sq, sin_sq, hc]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with e | e
      · exact e
      simp only [turnY] at hy'
      rcases lt_trichotomy (sin (2 * π * t)) 0 with k | k | k
      · nlinarith [turnWidth_neg (show 2 * sin (2 * π * t) < 0 by linarith),
          turnWidth_pos (show 0 < 2 * sin (2 * π * s) by linarith)]
      · linarith
      · nlinarith [turnWidth_pos (show 0 < 2 * sin (2 * π * t) by linarith),
          turnWidth_neg (show 2 * sin (2 * π * s) < 0 by linarith)]
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj hc hs)
    refine ⟨Subsingleton.elim _ _, -k, ?_⟩
    push_cast
    nlinarith [mul_left_cancel₀ (show 2 * π ≠ 0 by positivity)
      (show 2 * π * (s - t) = 2 * π * (k : ℝ) by linarith)]
  · have hd' : curveVelocity thickeningModel (fun u => (turnBand u).proj) t =
        ((!₂[deriv (fun t => 1 - cos (2 * π * t) / 2) t, deriv (fun t => turnY (2 * π * t)) t] :
          EuclideanSpace ℝ (Fin 2)), deriv (fun t => 1 / 2 - turnY (2 * π * t) / 2) t) :=
      curveVelocity_halfPlane x0 (hx.differentiable (by simp) t).hasDerivAt
        (hy.differentiable (by simp) t).hasDerivAt (hz.differentiable (by simp) t).hasDerivAt _
    show LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 2) × ℝ)
      ![curveVelocity thickeningModel (fun u => (turnBand u).proj) t, ((0, 1 / 2) :
        EuclideanSpace ℝ (Fin 2) × ℝ)]
    rw [hd', LinearIndependent.pair_iff]
    intro a b hab
    have h1 := congrArg Prod.fst hab
    have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h1
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h1
    have e2 := congrArg Prod.snd hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply, mul_zero,
      add_zero, Prod.fst_zero, Prod.snd_zero] at e0 e1 e2
    have ha : a = 0 := by
      have dx : HasDerivAt (fun t => 1 - cos (2 * π * t) / 2) _ t :=
        (((hasDerivAt_cos _).comp t (hθ t)).div_const 2).const_sub 1
      rcases eq_or_ne (sin (2 * π * t)) 0 with k | k
      · have dy : HasDerivAt (fun t => turnY (2 * π * t)) (cos (2 * π * t) * (2 * π)) t :=
          (hasDerivAt_turnY k).comp t (hθ t)
        rw [dy.deriv] at e1
        refine (mul_eq_zero.1 e1).resolve_right (mul_ne_zero (fun hc => ?_) (by positivity))
        nlinarith [sin_sq_add_cos_sq (2 * π * t)]
      · rw [dx.deriv] at e0
        refine (mul_eq_zero.1 e0).resolve_right ?_
        simpa [hπ.ne'] using k
    exact ⟨ha, by simpa [ha] using e2⟩

/-- The circle that completes the turnback, as a stated tangle without arcs. -/
def turnStated : StatedTangle (EuclideanHalfSpace 2) where
  numLoops := 1
  numArcs := 0
  loop _ := turnBand
  arc i := i.elim0
  state p := p.1.elim0
  isTangleBand :=
    { loops := isFramedLinkBand_turnBand
      smooth := fun i => i.elim0
      injective := fun i => i.elim0
      disjoint := fun _ j => j.elim0
      loop_height := fun _ t => by
        have := abs_le.1 (abs_turnWidth_le (2 * sin (2 * π * t)))
        show 1 / 2 - turnY (2 * π * t) / 2 ∈ Ioo (0 : ℝ) 1
        simp only [turnY]
        constructor <;> linarith
      arc_height := fun i => i.elim0
      loop_interior := fun _ t => (isInteriorPoint_halfPlane _).2 (by
        show 0 < (halfPlanePoint !₂[1 - cos (2 * π * t) / 2, turnY (2 * π * t), 0]).1 0
        rw [val_halfPlanePoint (by simp; linarith [cos_le_one (2 * π * t)])]
        simp
        linarith [cos_le_one (2 * π * t)])
      arc_interior := fun i => i.elim0
      end_boundary := fun i => i.elim0
      transverse := fun i => i.elim0
      independent := fun i => i.elim0
      vertical := fun i => i.elim0
      heights_ne := fun p => p.1.elim0 }

/-- A point of the half cube in the column over the half plane at height `1/2` with half height
`1/2`, framed vertically. -/
def halfColumnPoint (p : EuclideanSpace ℝ (Fin 3)) : FramedPoint (EuclideanHalfSpace 2) :=
  verticalPoint (p 0) (p 1) (1 / 2 + 1 / 2 * p 2) (1 / 2)

lemma halfColumnPoint_mk (x y : ℝ) :
    halfColumnPoint !₂[x, y, -y] = verticalPoint x y (1 / 2 - y / 2) (1 / 2) := by
  simp only [halfColumnPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  congr 1
  ring

/-- In the half cube the U-shaped arc is the two strands, and beyond it the turnback. -/
lemma image_uBand : uBand '' Icc 0 1 =
    halfColumnPoint '' (turnbackModel ∩ {p | 1 ≤ p 0} ∪ strandsModel ∩ halfBox) := by
  have hπ := Real.pi_pos
  ext q
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨h1, h2⟩ := arcAngle_mem ht
    refine ⟨!₂[arcX (arcAngle t), turnY (arcAngle t), -turnY (arcAngle t)], ?_,
      halfColumnPoint_mk _ _⟩
    by_cases hm : π / 2 ≤ arcAngle t ∧ arcAngle t ≤ 3 * π / 2
    · have hc := Real.cos_nonpos_of_pi_div_two_le_of_le hm.1 (by linarith [hm.2])
      have hx : arcX (arcAngle t) = 1 - Real.cos (arcAngle t) / 2 := by
        rw [arcX, pull_eq_zero hm.1 hm.2, sub_zero]
      exact .inl ⟨⟨arcAngle t, by simp [hx], rfl, rfl⟩, by simp [hx]; linarith⟩
    · have hy : turnY (arcAngle t) ^ 2 = 1 / 16 ∧ arcX (arcAngle t) < 1 := by
        have one : arcX (π / 2) = 1 ∧ arcX (3 * π / 2) = 1 := by
          constructor <;> rw [arcX, pull_eq_zero (by linarith) (by linarith)]
          · simp
          · rw [show 3 * π / 2 = π / 2 + Real.pi by ring, Real.cos_add_pi]
            simp
        rcases not_and_or.1 hm with h | h <;> push Not at h
        · constructor
          · rw [turnY, turnWidth_of_ge]
            · norm_num
            · have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := π / 6)
                (y := arcAngle t) (by linarith) h.le h1
              rw [Real.sin_pi_div_six] at this
              linarith
          · rw [← one.1]
            exact strictMonoOn_arcX ⟨h1, by linarith⟩ ⟨by linarith, by linarith⟩ h
        · constructor
          · rw [turnY, turnWidth_of_le]
            · norm_num
            · have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := π / 6)
                (y := 2 * π - arcAngle t) (by linarith) (by linarith) (by linarith)
              rw [Real.sin_pi_div_six, Real.sin_two_pi_sub] at this
              linarith
          · rw [← one.2]
            exact strictAntiOn_arcX ⟨by linarith, by linarith⟩ ⟨by linarith, h2⟩ h
      refine .inr ⟨⟨by simpa using hy.1, by simp⟩, by simpa using arcX_nonneg h1 h2,
        fun i => ?_⟩
      have hw := abs_turnWidth_le (2 * Real.sin (arcAngle t))
      fin_cases i
      · simpa [abs_of_nonneg (arcX_nonneg h1 h2)] using hy.2
      · simp [turnY]
        linarith
      · simp [turnY]
        linarith
  · rintro ⟨p, hp, rfl⟩
    suffices h : ∃ θ ∈ Icc (π / 6) (11 * π / 6), arcX θ = p 0 ∧ turnY θ = p 1 ∧
        p 2 = -(p 1) by
      obtain ⟨θ, hθ, e0, e1, e2⟩ := h
      refine ⟨(θ - π / 6) / (5 * π / 3), ⟨div_nonneg (by linarith [hθ.1])
        (by positivity), (div_le_one (by positivity)).2 (by linarith [hθ.2])⟩, ?_⟩
      have he : arcAngle ((θ - π / 6) / (5 * π / 3)) = θ := by
        rw [arcAngle]
        field_simp
        ring
      show uBand _ = _
      rw [uBand, he, e0, e1]
      refine Eq.trans ?_ (show verticalPoint _ _ _ _ = halfColumnPoint p from rfl)
      rw [e2]
      congr 1
      ring
    rcases hp with ⟨⟨θ, h0, h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h0, hlt⟩
    · have hcos : Real.cos θ ≤ 0 := by
        rw [mem_ofPred_eq] at h3
        linarith
      have ha := Real.arcsin_le_pi_div_two (Real.sin θ)
      have hb := Real.neg_pi_div_two_le_arcsin (Real.sin θ)
      have hs : Real.sin (π - Real.arcsin (Real.sin θ)) = Real.sin θ := by
        rw [Real.sin_pi_sub, Real.sin_arcsin (Real.neg_one_le_sin θ) (Real.sin_le_one θ)]
      have hc : Real.cos (π - Real.arcsin (Real.sin θ)) = Real.cos θ := by
        rw [Real.cos_pi_sub, Real.cos_arcsin, ← Real.cos_sq', Real.sqrt_sq_eq_abs,
          abs_of_nonpos hcos, neg_neg]
      refine ⟨π - Real.arcsin (Real.sin θ), ⟨by linarith, by linarith⟩, ?_, ?_, h2⟩
      · rw [arcX, pull_eq_zero (by linarith) (by linarith), hc, h0, sub_zero]
      · rw [turnY, hs, h1]
    · have hx := abs_lt.1 (hlt 0)
      have hcont := contDiff_arcX.continuous.continuousOn (s := Icc (π / 6) (π / 2))
      have one : arcX (π / 2) = 1 ∧ arcX (3 * π / 2) = 1 := by
        constructor <;> rw [arcX, pull_eq_zero (by linarith) (by linarith)]
        · simp
        · rw [show 3 * π / 2 = π / 2 + Real.pi by ring, Real.cos_add_pi]
          simp
      rcases eq_or_eq_neg_of_sq_eq_sq (p 1) (1 / 4) (by rw [h1]; norm_num) with e | e
      · obtain ⟨θ, hθ, he⟩ := intermediate_value_Icc (by linarith) hcont
          (show p 0 ∈ Icc _ _ by rw [arcX_start, one.1]; exact ⟨h0, hx.2.le⟩)
        refine ⟨θ, ⟨hθ.1, by linarith [hθ.2]⟩, he, ?_, h2⟩
        rw [turnY, turnWidth_of_ge, e]
        have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := π / 6) (y := θ)
          (by linarith) hθ.2 hθ.1
        rw [Real.sin_pi_div_six] at this
        linarith
      · obtain ⟨θ, hθ, he⟩ := intermediate_value_Icc' (show 3 * π / 2 ≤ 11 * π / 6 by
            linarith) contDiff_arcX.continuous.continuousOn
          (show p 0 ∈ Icc _ _ by rw [arcX_end, one.2]; exact ⟨h0, hx.2.le⟩)
        refine ⟨θ, ⟨by linarith [hθ.1], hθ.2⟩, he, ?_, h2⟩
        rw [turnY, turnWidth_of_le, e]
        have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := π / 6)
          (y := 2 * π - θ) (by linarith) (by linarith [hθ.1]) (by linarith [hθ.2])
        rw [Real.sin_pi_div_six, Real.sin_two_pi_sub] at this
        linarith

/-- The circle of the turnback is the turnback model in and beyond the half cube. -/
lemma range_turnBand : range turnBand =
    halfColumnPoint '' (turnbackModel ∩ {p | 1 ≤ p 0} ∪ turnbackModel ∩ halfBox) := by
  ext q
  constructor
  · rintro ⟨t, rfl⟩
    have hm : !₂[1 - Real.cos (2 * Real.pi * t) / 2, turnY (2 * Real.pi * t),
        -turnY (2 * Real.pi * t)] ∈ turnbackModel := ⟨2 * Real.pi * t, by simp, rfl, rfl⟩
    refine ⟨_, ?_, halfColumnPoint_mk _ _⟩
    rcases le_or_gt 1 (1 - Real.cos (2 * Real.pi * t) / 2) with h | h
    · exact .inl ⟨hm, by simpa using h⟩
    · have hw := abs_turnWidth_le (2 * Real.sin (2 * Real.pi * t))
      have hc := Real.cos_le_one (2 * Real.pi * t)
      refine .inr ⟨hm, by simp; linarith, fun i => ?_⟩
      fin_cases i
      · simp
        exact abs_lt.2 ⟨by linarith, h⟩
      · simp [turnY]
        linarith
      · simp [turnY]
        linarith
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨θ, h0, h1, h2⟩ : p ∈ turnbackModel := by
      rcases hp with hp | hp <;> exact hp.1
    refine ⟨θ / (2 * π), ?_⟩
    show turnBand _ = _
    rw [turnBand, show 2 * Real.pi * (θ / (2 * π)) = θ by field_simp]
    refine Eq.trans ?_ (show verticalPoint _ _ _ _ = halfColumnPoint p from rfl)
    rw [h2, h0, h1, turnY]
    congr 1
    ring

end Canon.Skein
