import Canon.Other.Proofs.Knot.Tangle.SlicedRealisation
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsDomain
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Arcs and a coupon in the round pants

In the upper half of the plane `y = 0` of the round pants: three arcs that join neighbouring
spheres, a square on the axis, one arc that joins the square to the top of the large sphere and
two that join it to the tops of the small ones. These two start at the distance `δ` from the axis.
Near their ends all arcs are straight, along radii of the spheres and vertical at the square. The
three arcs are, within the pants, the zeros of `z - profile |x|` in that plane.

## Main definitions

* `Canon.RoundPants.core`, `Canon.RoundPants.couponPoint`, `Canon.RoundPants.profile`.
-/

noncomputable section

open Set Metric Module Function
open scoped Manifold ContDiff Topology

namespace Canon.RoundPants

/-- A point of the plane `y = 0`. -/
def planePoint (x z : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[x, 0, z]

@[simp] theorem planePoint_zero (x z : ℝ) : planePoint x z 0 = x := rfl

@[simp] theorem planePoint_one (x z : ℝ) : planePoint x z 1 = 0 := rfl

@[simp] theorem planePoint_two (x z : ℝ) : planePoint x z 2 = z := rfl

theorem planePoint_eq (x z : ℝ) :
    planePoint x z = x • !₂[1, 0, 0] + z • (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) := by
  ext i
  fin_cases i <;> simp [planePoint]

theorem planePoint_inj {x z x' z' : ℝ} : planePoint x z = planePoint x' z' ↔ x = x' ∧ z = z' :=
  ⟨fun h ↦ ⟨congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h,
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h⟩, fun h ↦ by rw [h.1, h.2]⟩

theorem smul_planePoint (c x z : ℝ) : c • planePoint x z = planePoint (c * x) (c * z) := by
  ext i
  fin_cases i <;> simp [planePoint]

theorem norm_sq_planePoint (x z : ℝ) : ‖planePoint x z‖ ^ 2 = x ^ 2 + z ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

theorem planeFraming_planePoint (x z : ℝ) :
    planeFraming (planePoint x z) = planePoint (-z) x := rfl

theorem planePoint_mem_region {x z : ℝ} (h₁ : x ^ 2 + z ^ 2 ≤ 16)
    (h₂ : 1 ≤ (x + 2) ^ 2 + z ^ 2) (h₃ : 1 ≤ (x - 2) ^ 2 + z ^ 2) : planePoint x z ∈ region := by
  refine mem_region.2 ⟨?_, ?_, ?_⟩
  · nlinarith [norm_sq_planePoint x z, norm_nonneg (planePoint x z)]
  · have := norm_sq_sub_leftCentre (planePoint x z)
    simp only [planePoint_zero, planePoint_one, planePoint_two] at this
    nlinarith [norm_nonneg (planePoint x z - leftCentre)]
  · have := norm_sq_sub_rightCentre (planePoint x z)
    simp only [planePoint_zero, planePoint_one, planePoint_two] at this
    nlinarith [norm_nonneg (planePoint x z - rightCentre)]

theorem contDiff_planePoint {x z : ℝ → ℝ} (hx : ContDiff ℝ ∞ x) (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ fun t ↦ planePoint (x t) (z t) := by
  simp only [planePoint_eq]
  fun_prop

theorem hasDerivAt_planePoint {x z : ℝ → ℝ} {x' z' t : ℝ} (hx : HasDerivAt x x' t)
    (hz : HasDerivAt z z' t) :
    HasDerivAt (fun t ↦ planePoint (x t) (z t)) (planePoint x' z') t := by
  simp only [planePoint_eq]
  exact (hx.smul_const _).add (hz.smul_const _)

/-! ### The arcs -/

theorem fin_six (i : Fin 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  revert i; decide

theorem fin_three (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by
  revert j; decide

/-- The smooth step from `0` on `t ≤ 3/10` to `1` on `7/10 ≤ t`. -/
def step (t : ℝ) : ℝ := Real.smoothTransition (5 / 2 * (t - 3 / 10))

theorem contDiff_step : ContDiff ℝ ∞ step :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem monotone_step : Monotone step := fun _ _ h ↦
  Real.smoothTransition.monotone (by linarith)

theorem step_of_le {t : ℝ} (h : t ≤ 3 / 10) : step t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem step_of_ge {t : ℝ} (h : 7 / 10 ≤ t) : step t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

@[simp] theorem step_zero : step 0 = 0 := step_of_le (by norm_num)

@[simp] theorem step_one : step 1 = 1 := step_of_ge (by norm_num)

theorem step_mem (t : ℝ) : step t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem step_one_sub (t : ℝ) : step (1 - t) = 1 - step t := by
  have h := Real.smoothTransition.pos_denom (5 / 2 * (t - 3 / 10))
  unfold step Real.smoothTransition
  rw [show 5 / 2 * (1 - t - 3 / 10) = 1 - 5 / 2 * (t - 3 / 10) by ring, sub_sub_cancel,
    add_comm (expNegInvGlue (1 - 5 / 2 * (t - 3 / 10))), eq_sub_iff_add_eq, ← add_div,
    add_comm (expNegInvGlue (1 - 5 / 2 * (t - 3 / 10))), div_self h.ne']

theorem two_thirds_le_step {t : ℝ} (h : 3 / 5 ≤ t) : 2 / 3 ≤ step t := by
  refine le_trans ?_ (monotone_step h)
  have he := Real.add_one_le_exp (8 / 3 : ℝ)
  have e : expNegInvGlue (3 / 4) = Real.exp (8 / 3) * expNegInvGlue (1 / 4) := by
    rw [expNegInvGlue, expNegInvGlue, if_neg (by norm_num), if_neg (by norm_num), ← Real.exp_add]
    norm_num
  have hp : 0 < expNegInvGlue (1 / 4) := expNegInvGlue.pos_of_pos (by norm_num)
  rw [step, Real.smoothTransition, show 5 / 2 * (3 / 5 - 3 / 10) = (3 / 4 : ℝ) by norm_num,
    show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num, e, le_div_iff₀ (by positivity)]
  nlinarith

/-- The rise of the middle arc: `t` near `0` and `1 - t` near `1`, symmetric about `1/2`. -/
def bend (t : ℝ) : ℝ := t + (1 - 2 * t) * step t

theorem contDiff_bend : ContDiff ℝ ∞ bend :=
  contDiff_id.add ((contDiff_const.sub (contDiff_const.mul contDiff_id)).mul contDiff_step)

theorem bend_of_le {t : ℝ} (h : t ≤ 3 / 10) : bend t = t := by simp [bend, step_of_le h]

theorem bend_of_ge {t : ℝ} (h : 7 / 10 ≤ t) : bend t = 1 - t := by
  rw [bend, step_of_ge h]; ring

theorem bend_one_sub (t : ℝ) : bend (1 - t) = bend t := by
  simp only [bend, step_one_sub]; ring

theorem bend_pos {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : 0 < bend t := by
  obtain ⟨a, b⟩ := step_mem t
  unfold bend
  rcases a.eq_or_lt with e | e
  · rw [← e]; linarith
  · nlinarith [mul_nonneg (sub_nonneg.2 b) h0.le, mul_pos e (sub_pos.2 h1)]

theorem bend_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : bend t ∈ Icc (0 : ℝ) (1 / 2) := by
  obtain ⟨a, b⟩ := step_mem t
  obtain ⟨h0, h1⟩ := ht
  unfold bend
  refine ⟨by nlinarith, ?_⟩
  rcases le_total t (1 / 2) with h | h
  · have := monotone_step h
    have := step_one_sub (1 / 2)
    norm_num at this
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - 2 * t by linarith)
      (show (0 : ℝ) ≤ 1 / 2 - step t by linarith)]
  · have := monotone_step h
    have := step_one_sub (1 / 2)
    norm_num at this
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 * t - 1 by linarith)
      (show (0 : ℝ) ≤ step t - 1 / 2 by linarith)]

theorem deriv_step_of_mem {t : ℝ} (h : t < 3 / 10 ∨ 7 / 10 < t) : deriv step t = 0 := by
  rcases h with h | h
  · have e : step =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds h] with u hu using step_of_le (le_of_lt hu)
    rw [e.deriv_eq, deriv_const]
  · have e : step =ᶠ[𝓝 t] fun _ ↦ 1 := by
      filter_upwards [Ioi_mem_nhds h] with u hu using step_of_ge (le_of_lt hu)
    rw [e.deriv_eq, deriv_const]

@[simp] theorem deriv_step_zero : deriv step 0 = 0 := deriv_step_of_mem (by norm_num)

@[simp] theorem deriv_step_one : deriv step 1 = 0 := deriv_step_of_mem (by norm_num)

theorem hasDerivAt_step (t : ℝ) : HasDerivAt step (deriv step t) t :=
  (contDiff_step.differentiable (by simp) t).hasDerivAt

theorem contDiff_deriv_step : ContDiff ℝ ∞ (deriv step) :=
  (contDiff_infty_iff_deriv.1 contDiff_step).2

/-- Half the height of the square. -/
def squareHalf : ℝ := 1 / 4

theorem squareHalf_pos : 0 < squareHalf := by norm_num [squareHalf]

theorem squareHalf_le : squareHalf ≤ 1 / 4 := le_rfl

/-- The distance from the axis of each of the two upper ports of the square. -/
def portOffset : ℝ := 1 / 12

theorem portOffset_pos : 0 < portOffset := by norm_num [portOffset]

theorem portOffset_le : portOffset ≤ 1 / 12 := le_rfl

/-- A bounded function, the identity on `|u| ≤ 7/10`. -/
def squash (u : ℝ) : ℝ := u * Real.smoothTransition (2 - 2 * u ^ 2)

theorem contDiff_squash : ContDiff ℝ ∞ squash :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem squash_of_abs_le {u : ℝ} (h : |u| ≤ 7 / 10) : squash u = u := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  rw [squash, Real.smoothTransition.one_of_one_le (by nlinarith), mul_one]

theorem abs_squash_le_one (u : ℝ) : |squash u| ≤ 1 := by
  rcases le_or_gt |u| 1 with h | h
  · rw [squash, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_one₀ h (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
  · rw [squash, Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs u])]
    simp

/-- The abscissas of the six arcs. -/
def coreX (δ : ℝ) : Fin 6 → ℝ → ℝ :=
  ![fun t ↦ -16 / 5 + 2 / 5 * t, fun t ↦ -6 / 5 + 12 / 5 * t, fun t ↦ 14 / 5 + 2 / 5 * t,
    fun _ ↦ 0, fun t ↦ -δ - (2 - δ) * step t,
    fun t ↦ δ + (2 - δ) * step t]

/-- The heights of the six arcs. -/
def coreZ : Fin 6 → ℝ → ℝ :=
  ![fun t ↦ 12 / 5 - 3 / 10 * t - 3 / 2 * step t, fun t ↦ 3 / 5 + 9 / 5 * bend t,
    fun t ↦ 3 / 5 + 3 / 10 * t + 3 / 2 * step t, fun t ↦ 4 - (3 / 2 - squareHalf) * t,
    fun t ↦ 5 / 2 - squareHalf - (3 / 2 - squareHalf) * t,
    fun t ↦ 5 / 2 - squareHalf - (3 / 2 - squareHalf) * t]

/-- The horizontal speeds of the six arcs. -/
def speedX (δ : ℝ) : Fin 6 → ℝ → ℝ :=
  ![fun _ ↦ 2 / 5, fun _ ↦ 12 / 5, fun _ ↦ 2 / 5, fun _ ↦ 0,
    fun t ↦ -(2 - δ) * deriv step t,
    fun t ↦ (2 - δ) * deriv step t]

/-- The vertical speeds of the six arcs. -/
def speedZ : Fin 6 → ℝ → ℝ :=
  ![fun t ↦ -(3 / 10) - 3 / 2 * deriv step t,
    fun t ↦ 9 / 5 * (1 - 2 * step t + (1 - 2 * t) * deriv step t),
    fun t ↦ 3 / 10 + 3 / 2 * deriv step t, fun _ ↦ -(3 / 2 - squareHalf),
    fun _ ↦ -(3 / 2 - squareHalf), fun _ ↦ -(3 / 2 - squareHalf)]

/-- The six arcs: from the large sphere to the left one, from the left to the right one, from the
right to the large one, from the large one to the square and from the square to the left and to
the right one. -/
def core (δ : ℝ) (i : Fin 6) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  planePoint (coreX δ i t) (coreZ i t)

/-- The velocities of the arcs. -/
def speed (δ : ℝ) (i : Fin 6) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  planePoint (speedX δ i t) (speedZ i t)

variable {δ : ℝ}

theorem contDiff_core (δ : ℝ) (i : Fin 6) : ContDiff ℝ ∞ (core δ i) := by
  have := contDiff_step
  have := contDiff_bend
  refine contDiff_planePoint ?_ ?_ <;> obtain rfl | rfl | rfl | rfl | rfl | rfl := fin_six i <;>
    simp [coreX, coreZ] <;> fun_prop

theorem contDiff_framing (δ : ℝ) (i : Fin 6) : ContDiff ℝ ∞ fun t ↦ planeFraming (speed δ i t) := by
  have := contDiff_step
  have := contDiff_deriv_step
  simp only [speed, planeFraming_planePoint]
  refine contDiff_planePoint ?_ ?_ <;> obtain rfl | rfl | rfl | rfl | rfl | rfl := fin_six i <;>
    simp [speedX, speedZ] <;> fun_prop

theorem hasDerivAt_core (δ : ℝ) (i : Fin 6) (t : ℝ) : HasDerivAt (core δ i) (speed δ i t) t := by
  have h := hasDerivAt_step t
  have hid := hasDerivAt_id' t
  refine hasDerivAt_planePoint ?_ ?_ <;> obtain rfl | rfl | rfl | rfl | rfl | rfl := fin_six i
  · exact ((hid.const_mul (2 / 5 : ℝ)).const_add (-16 / 5 : ℝ)).congr_deriv (by simp [speedX])
  · exact ((hid.const_mul (12 / 5 : ℝ)).const_add (-6 / 5 : ℝ)).congr_deriv (by simp [speedX])
  · exact ((hid.const_mul (2 / 5 : ℝ)).const_add (14 / 5 : ℝ)).congr_deriv (by simp [speedX])
  · exact (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp [speedX])
  · exact ((h.const_mul (2 - δ)).const_sub (-δ)).congr_deriv
      (by simp [speedX]; ring)
  · exact ((h.const_mul (2 - δ)).const_add δ).congr_deriv (by simp [speedX])
  · exact (((hid.const_mul (3 / 10 : ℝ)).const_sub (12 / 5 : ℝ)).sub
      (h.const_mul (3 / 2 : ℝ))).congr_deriv (by simp [speedZ])
  · exact (((hid.add (((hid.const_mul (2 : ℝ)).const_sub 1).mul h)).const_mul
      (9 / 5 : ℝ)).const_add (3 / 5 : ℝ)).congr_deriv (by simp [speedZ]; ring)
  · exact (((hid.const_mul (3 / 10 : ℝ)).const_add (3 / 5 : ℝ)).add
      (h.const_mul (3 / 2 : ℝ))).congr_deriv (by simp [speedZ])
  · exact ((hid.const_mul (3 / 2 - squareHalf)).const_sub 4).congr_deriv (by simp [speedZ])
  all_goals exact ((hid.const_mul (3 / 2 - squareHalf)).const_sub
    (5 / 2 - squareHalf)).congr_deriv (by simp [speedZ])

theorem speed_ne_zero (δ : ℝ) (i : Fin 6) (t : ℝ) : speed δ i t ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
  simp [speed] at h0 h2
  have := squareHalf_le
  obtain rfl | rfl | rfl | rfl | rfl | rfl := fin_six i <;> simp [speedX, speedZ] at h0 h2
  all_goals linarith

theorem linearIndependent_framing (δ : ℝ) (i : Fin 6) (t : ℝ) :
    LinearIndependent ℝ ![speed δ i t, planeFraming (speed δ i t)] := by
  refine LinearIndependent.pair_iff.2 fun a b h ↦ ?_
  set x := speedX δ i t with hx
  set z := speedZ i t with hz
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
  simp [speed, planeFraming_planePoint, ← hx, ← hz] at h0 h2
  have hne : 0 < x ^ 2 + z ^ 2 := by
    rcases eq_or_ne x 0 with e | e
    · refine add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero fun e' ↦ ?_)
      exact speed_ne_zero δ i t (by
        simp only [speed, ← hx, ← hz, e, e']
        ext j; fin_cases j <;> simp [planePoint])
    · positivity
  have ha : a * (x ^ 2 + z ^ 2) = 0 := by linear_combination x * h0 + z * h2
  have hb : b * (x ^ 2 + z ^ 2) = 0 := by linear_combination x * h2 - z * h0
  exact ⟨(mul_eq_zero.1 ha).resolve_right hne.ne', (mul_eq_zero.1 hb).resolve_right hne.ne'⟩

/-- The first four arcs lie in boxes. -/
theorem core_bounds (δ : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (coreX δ 0 t ∈ Icc (-16 / 5 : ℝ) (-14 / 5) ∧ coreZ 0 t ∈ Icc (3 / 5 : ℝ) (12 / 5)) ∧
    (coreX δ 1 t ∈ Icc (-6 / 5 : ℝ) (6 / 5) ∧ coreZ 1 t ∈ Icc (3 / 5 : ℝ) (3 / 2)) ∧
    (coreX δ 2 t ∈ Icc (14 / 5 : ℝ) (16 / 5) ∧ coreZ 2 t ∈ Icc (3 / 5 : ℝ) (12 / 5)) ∧
    (coreX δ 3 t = 0 ∧ coreZ 3 t ∈ Icc (5 / 2 + squareHalf) 4) := by
  obtain ⟨hs0, hs1⟩ := step_mem t
  obtain ⟨hb0, hb1⟩ := bend_mem ht
  obtain ⟨h0, h1⟩ := ht
  have := squareHalf_le
  have := squareHalf_pos
  simp [coreX, coreZ]
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

/-- The last two arcs lie on either side of the axis and above the middle one. -/
theorem leg_bounds (hδ : δ ∈ Icc 0 portOffset) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    coreX δ 4 t ∈ Icc (-2 : ℝ) (-δ) ∧ coreX δ 5 t = -coreX δ 4 t ∧
      coreZ 5 t = coreZ 4 t ∧ coreZ 4 t ∈ Icc (1 : ℝ) (5 / 2 - squareHalf) ∧
      (coreX δ 4 t < -6 / 5 ∨ 3 / 2 < coreZ 4 t) := by
  obtain ⟨hs0, hs1⟩ := step_mem t
  have := squareHalf_le
  have := squareHalf_pos
  have := portOffset_le
  obtain ⟨_, _⟩ := hδ
  obtain ⟨h0, h1⟩ := ht
  simp [coreX, coreZ]
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · nlinarith
  · nlinarith
  · ring
  · nlinarith
  · nlinarith
  · rcases le_or_gt (3 / 5) t with h | h
    · left
      have := two_thirds_le_step h
      nlinarith
    · right; nlinarith

theorem core_mem_region (hδ : δ ∈ Icc 0 portOffset) (i : Fin 6) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    core δ i t ∈ region := by
  obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, ⟨⟨b1, b2⟩, b3, b4⟩, ⟨⟨c1, c2⟩, c3, c4⟩, d1, d3, d4⟩ :=
    core_bounds δ ht
  obtain ⟨⟨e1, e2⟩, f1, f3, ⟨e3, e4⟩, -⟩ := leg_bounds hδ ht
  have h₁ := squareHalf_pos
  have h₂ := hδ.1
  obtain rfl | rfl | rfl | rfl | rfl | rfl := fin_six i
  · exact planePoint_mem_region (by nlinarith only [a1, a2, a3, a4])
      (by nlinarith only [a1, a2, a3, a4]) (by nlinarith only [a1, a2, a3, a4])
  · exact planePoint_mem_region (by nlinarith only [b1, b2, b3, b4])
      (by nlinarith only [b1, b2, b3, b4]) (by nlinarith only [b1, b2, b3, b4])
  · exact planePoint_mem_region (by nlinarith only [c1, c2, c3, c4])
      (by nlinarith only [c1, c2, c3, c4]) (by nlinarith only [c1, c2, c3, c4])
  · exact planePoint_mem_region (by rw [d1]; nlinarith only [d3, d4, h₁])
      (by nlinarith only [d3, h₁]) (by nlinarith only [d3, h₁])
  · exact planePoint_mem_region (by nlinarith only [e1, e2, e3, e4, h₁, h₂])
      (by nlinarith only [e3]) (by nlinarith only [e3])
  · exact planePoint_mem_region (by rw [f1, f3]; nlinarith only [e1, e2, e3, e4, h₁, h₂])
      (by rw [f3]; nlinarith only [e3]) (by rw [f3]; nlinarith only [e3])

/-- Different arcs do not meet. -/
theorem core_ne (hδ : δ ∈ Icc 0 portOffset) {i j : Fin 6} (hij : i < j)
    (h45 : i = 4 → j = 5 → 0 < δ) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : core δ i s ≠ core δ j t := fun h ↦ by
  obtain ⟨hx, hz⟩ := planePoint_inj.1 h
  have hd := hδ.1
  have hq := squareHalf_le
  have hp := squareHalf_pos
  obtain ⟨⟨⟨-, a2⟩, -, a4⟩, ⟨⟨-, b2⟩, -, b4⟩, ⟨⟨c1, -⟩, -, -⟩, -, d3, -⟩ := core_bounds δ hs
  obtain ⟨-, ⟨⟨b1', -⟩, -, -⟩, ⟨⟨c1', -⟩, -, -⟩, d1', d3', -⟩ := core_bounds δ ht
  obtain ⟨⟨e1, e2⟩, -, -, -, -⟩ := leg_bounds hδ hs
  obtain ⟨⟨e1', e2'⟩, f1', f3', ⟨-, e4'⟩, e5'⟩ := leg_bounds hδ ht
  obtain rfl | rfl | rfl | rfl | rfl | rfl := fin_six i <;>
    obtain rfl | rfl | rfl | rfl | rfl | rfl := fin_six j <;>
      first
      | exact absurd hij (by decide)
      | linarith only [hx, a2, b1', c1', d1', e1', e2', f1', hd]
      | linarith only [hx, b2, c1', hd]
      | linarith only [hz, b4, d3', hp]
      | linarith only [hx, c1, d1', e1', e2', f1', hd]
      | linarith only [hz, d3, e4', f3', hp]
      | linarith only [hx, e2, e2', f1', h45 rfl rfl]
      | (rcases e5' with e | e <;> first
          | linarith only [hz, b4, f3', e]
          | linarith only [hx, b2, e, f1']
          | (obtain ⟨-, ⟨⟨b1, -⟩, -, -⟩, -⟩ := core_bounds δ hs; linarith only [hx, b1, e]))

theorem injective_core (hδ : δ ∈ Icc 0 portOffset) {s : Set (Fin 6)}
    (hs : 4 ∈ s → 5 ∈ s → 0 < δ) :
    InjOn (fun p : Fin 6 × ℝ ↦ core δ p.1 p.2) (s ×ˢ Icc (0 : ℝ) 1) := by
  rintro ⟨i, u⟩ ⟨hi : i ∈ s, hu : u ∈ Icc (0 : ℝ) 1⟩ ⟨j, t⟩
    ⟨hj : j ∈ s, ht : t ∈ Icc (0 : ℝ) 1⟩ h
  obtain hij | rfl | hij := lt_trichotomy i j
  · exact absurd h (core_ne hδ hij (fun e e' ↦ hs (e ▸ hi) (e' ▸ hj)) hu ht)
  · obtain ⟨hx, hz⟩ := planePoint_inj.1 h
    refine Prod.ext rfl ?_
    show u = t
    have := squareHalf_le
    obtain rfl | rfl | rfl | rfl | rfl | rfl := fin_six i <;>
      simp [coreX, coreZ] at hx hz <;> first | linarith | skip
    all_goals rcases hz with e | e <;> linarith
  · exact absurd h.symm (core_ne hδ hij (fun e e' ↦ hs (e ▸ hj) (e' ▸ hi)) ht hu)

theorem endpoint_of_mem_sphere (hδ : δ ∈ Icc 0 portOffset) (i : Fin 6) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1)
    (h : ‖core δ i t‖ = 4 ∨ ‖core δ i t - leftCentre‖ = 1 ∨ ‖core δ i t - rightCentre‖ = 1) :
    t = 0 ∧ i ≠ 4 ∧ i ≠ 5 ∨ t = 1 ∧ i ≠ 3 := by
  have h' : coreX δ i t ^ 2 + coreZ i t ^ 2 = 16 ∨ (coreX δ i t + 2) ^ 2 + coreZ i t ^ 2 = 1 ∨
      (coreX δ i t - 2) ^ 2 + coreZ i t ^ 2 = 1 := by
    have e1 := norm_sq_planePoint (coreX δ i t) (coreZ i t)
    have e2 := norm_sq_sub_leftCentre (core δ i t)
    have e3 := norm_sq_sub_rightCentre (core δ i t)
    simp only [core, planePoint_zero, planePoint_one, planePoint_two] at e2 e3
    rcases h with h | h | h
    · left; rw [core] at h; rw [h] at e1; linarith
    · right; left; rw [core] at h; rw [h] at e2; linarith
    · right; right; rw [core] at h; rw [h] at e3; linarith
  obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, ⟨⟨b1, b2⟩, b3, b4⟩, ⟨⟨c1, c2⟩, c3, c4⟩, d1, d3, d4⟩ :=
    core_bounds δ ht
  obtain ⟨⟨e1, e2⟩, f1, f3, ⟨e3, e4⟩, -⟩ := leg_bounds hδ ht
  obtain ⟨hs0, hs1⟩ := step_mem t
  obtain ⟨h0, h1⟩ := ht
  have := squareHalf_le
  have := squareHalf_pos
  obtain rfl | rfl | rfl | rfl | rfl | rfl := fin_six i
  · rcases h' with e | e | e
    · have : coreX δ 0 t ≤ -16 / 5 := by nlinarith only [e, a1, a2, a3, a4]
      exact Or.inl ⟨by simp [coreX] at this; linarith, by decide⟩
    · have : -14 / 5 ≤ coreX δ 0 t := by nlinarith only [e, a1, a2, a3, a4]
      exact Or.inr ⟨by simp [coreX] at this; linarith, by decide⟩
    · exfalso; nlinarith only [e, a1, a2, a3, a4]
  · rcases h' with e | e | e
    · exfalso; nlinarith only [e, b1, b2, b3, b4]
    · have : coreX δ 1 t ≤ -6 / 5 := by nlinarith only [e, b1, b2, b3, b4]
      exact Or.inl ⟨by simp [coreX] at this; linarith, by decide⟩
    · have : 6 / 5 ≤ coreX δ 1 t := by nlinarith only [e, b1, b2, b3, b4]
      exact Or.inr ⟨by simp [coreX] at this; linarith, by decide⟩
  · rcases h' with e | e | e
    · have : 16 / 5 ≤ coreX δ 2 t := by nlinarith only [e, c1, c2, c3, c4]
      exact Or.inr ⟨by simp [coreX] at this; linarith, by decide⟩
    · exfalso; nlinarith only [e, c1, c2, c3, c4]
    · have : coreX δ 2 t ≤ 14 / 5 := by nlinarith only [e, c1, c2, c3, c4]
      exact Or.inl ⟨by simp [coreX] at this; linarith, by decide⟩
  · rcases h' with e | e | e <;> rw [d1] at e
    · have hz : 4 ≤ coreZ 3 t := by nlinarith only [e, d3, squareHalf_pos]
      refine Or.inl ⟨?_, by decide⟩
      simp [coreZ] at hz
      nlinarith only [hz, h0, squareHalf_le]
    · exfalso; nlinarith only [e, d3, squareHalf_pos]
    · exfalso; nlinarith only [e, d3, squareHalf_pos]
  all_goals
    have hz : coreZ 4 t ≤ 1 := by
      rcases h' with e | e | e <;>
        nlinarith only [e, e1, e2, e3, e4, f1, f3, squareHalf_pos, hδ.1]
    refine Or.inr ⟨?_, by decide⟩
    simp [coreZ] at hz
    nlinarith only [hz, h1, squareHalf_le]

theorem core_endpoints (δ : ℝ) :
    (core δ 0 0 = planePoint (-16 / 5) (12 / 5) ∧ core δ 0 1 = planePoint (-14 / 5) (3 / 5)) ∧
    (core δ 1 0 = planePoint (-6 / 5) (3 / 5) ∧ core δ 1 1 = planePoint (6 / 5) (3 / 5)) ∧
      core δ 2 0 = planePoint (14 / 5) (3 / 5) ∧ core δ 2 1 = planePoint (16 / 5) (12 / 5) := by
  simp only [core, planePoint_inj]
  norm_num [coreX, coreZ, bend, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

/-! ### The square -/

/-- The square of the coupon, turned by a half turn: affine on the unit square. -/
def couponPoint (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  planePoint (-(squash (q.1 - 1 / 2) / 2)) (5 / 2 - squash (q.2 - 1 / 2) / 2)

theorem contDiff_couponPoint : ContDiff ℝ ∞ couponPoint := by
  have := contDiff_squash
  unfold couponPoint
  simp only [planePoint_eq]
  fun_prop

theorem couponPoint_mem_region (q : ℝ × ℝ) : couponPoint q ∈ region := by
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_squash_le_one (q.1 - 1 / 2))
  obtain ⟨h3, h4⟩ := abs_le.1 (abs_squash_le_one (q.2 - 1 / 2))
  exact planePoint_mem_region (by nlinarith) (by nlinarith) (by nlinarith)

theorem couponPoint_eq {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ × ℝ) 1) :
    couponPoint q = planePoint (1 / 4 - q.1 / 2) (11 / 4 - q.2 / 2) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
  rw [couponPoint, squash_of_abs_le (abs_le.2 ⟨by simp at *; linarith, by simp at *; linarith⟩),
    squash_of_abs_le (abs_le.2 ⟨by simp at *; linarith, by simp at *; linarith⟩)]
  congr 1 <;> ring

theorem couponPoint_bounds {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ × ℝ) 1) :
    couponPoint q 0 ∈ Icc (-1 / 4 : ℝ) (1 / 4) ∧
      couponPoint q 2 ∈ Icc (5 / 2 - squareHalf) (5 / 2 + squareHalf) := by
  rw [couponPoint_eq hq]
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
  simp [squareHalf] at *
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem injOn_couponPoint : InjOn couponPoint (Icc (0 : ℝ × ℝ) 1) := fun p hp q hq h ↦ by
  rw [couponPoint_eq hp, couponPoint_eq hq, planePoint_inj] at h
  exact Prod.ext (by linarith [h.1]) (by linarith [h.2])

theorem core_notMem_coupon (hδ : δ ∈ Icc 0 portOffset) (i : Fin 6) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hi : (i = 3 → t ≠ 1) ∧ (i = 4 ∨ i = 5 → t ≠ 0)) {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ × ℝ) 1) :
    core δ i t ≠ couponPoint q := fun h ↦ by
  obtain ⟨⟨q1, q2⟩, q3, q4⟩ := couponPoint_bounds hq
  rw [← h] at q1 q2 q3 q4
  obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, ⟨⟨b1, b2⟩, b3, b4⟩, ⟨⟨c1, c2⟩, c3, c4⟩, d1, d3, d4⟩ :=
    core_bounds δ ht
  obtain ⟨-, -, f3, ⟨e3, e4⟩, -⟩ := leg_bounds hδ ht
  have := squareHalf_le
  have := squareHalf_pos
  simp only [core, planePoint_zero, planePoint_two] at q1 q2 q3 q4
  obtain rfl | rfl | rfl | rfl | rfl | rfl := fin_six i
  · linarith
  · linarith
  · linarith
  · refine hi.1 rfl ?_
    simp [coreZ] at q4
    nlinarith [ht.2]
  all_goals
    refine hi.2 (by simp) ?_
    simp [coreZ] at q3
    nlinarith [ht.1]

/-! ### The profile -/

/-- The height of the three arcs between spheres over a horizontal distance `a` from the axis,
extended over the holes and beyond the large sphere. -/
def profile (a : ℝ) : ℝ :=
  if a ≤ 6 / 5 then 3 / 5 + 9 / 5 * bend ((a + 6 / 5) * (5 / 12))
  else if a ≤ 14 / 5 then 3 / 5 - 1 / 5 * ((a - 6 / 5) * (14 / 5 - a))
  else if a ≤ 16 / 5 then 3 / 5 + 3 / 10 * (5 / 2 * (a - 14 / 5)) +
    3 / 2 * step (5 / 2 * (a - 14 / 5))
  else 12 / 5 + (a - 16 / 5)

theorem continuous_profile : Continuous profile := by
  have := contDiff_step.continuous
  have := contDiff_bend.continuous
  unfold profile
  refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const fun a e ↦ ?_
  · refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const fun a e ↦ ?_
    · refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
        fun a e ↦ ?_
      subst e; norm_num
    · subst e; norm_num
  · subst e; norm_num [bend]

theorem profile_low {a : ℝ} (h : a ≤ 6 / 5) :
    profile a = 3 / 5 + 9 / 5 * bend ((a + 6 / 5) * (5 / 12)) := if_pos h

theorem profile_abs_low {x : ℝ} (h : |x| ≤ 6 / 5) :
    profile |x| = 3 / 5 + 9 / 5 * bend ((x + 6 / 5) * (5 / 12)) := by
  rw [profile_low h]
  rcases abs_cases x with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
  rw [← bend_one_sub ((x + 6 / 5) * (5 / 12))]
  ring_nf

theorem profile_high {a : ℝ} (h₁ : 14 / 5 ≤ a) (h₂ : a ≤ 16 / 5) :
    profile a = 3 / 5 + 3 / 10 * (5 / 2 * (a - 14 / 5)) +
      3 / 2 * step (5 / 2 * (a - 14 / 5)) := by
  rw [profile, if_neg (by linarith)]
  rcases h₁.eq_or_lt with rfl | h
  · norm_num
  · rw [if_neg (by linarith), if_pos h₂]

theorem profile_pos {a : ℝ} (ha : 0 ≤ a) : 0 < profile a := by
  unfold profile
  split_ifs with h₁ h₂ h₃
  · linarith [(bend_mem (t := (a + 6 / 5) * (5 / 12)) ⟨by linarith, by linarith⟩).1]
  · nlinarith [sq_nonneg (a - 2)]
  · linarith [(step_mem (5 / 2 * (a - 14 / 5))).1]
  · linarith

theorem profile_lt_of_mid {a : ℝ} (h₁ : 6 / 5 < a) (h₂ : a < 14 / 5) : profile a < 3 / 5 := by
  rw [profile, if_neg (by linarith), if_pos h₂.le]
  nlinarith [mul_pos (sub_pos.2 h₁) (sub_pos.2 h₂)]

theorem lt_profile_of_low {a : ℝ} (h₀ : 0 ≤ a) (h : a < 6 / 5) : 3 / 5 < profile a := by
  rw [profile_low h.le]
  linarith [bend_pos (t := (a + 6 / 5) * (5 / 12)) (by linarith) (by linarith)]

theorem lt_profile_of_high {a : ℝ} (h : 14 / 5 < a) : 3 / 5 < profile a := by
  rw [profile, if_neg (by linarith), if_neg (by linarith)]
  split_ifs with h'
  · have := (step_mem (5 / 2 * (a - 14 / 5))).1
    linarith
  · linarith

theorem profile_lt_top {a : ℝ} (h₀ : 0 ≤ a) (h : a < 16 / 5) : profile a < 12 / 5 := by
  unfold profile
  split_ifs with h₁ h₂ h₃
  · linarith [(bend_mem (t := (a + 6 / 5) * (5 / 12)) ⟨by linarith, by linarith⟩).2]
  · nlinarith [mul_nonneg (show (0 : ℝ) ≤ a - 6 / 5 by linarith)
      (show (0 : ℝ) ≤ 14 / 5 - a by linarith)]
  · have := (step_mem (5 / 2 * (a - 14 / 5))).2
    linarith
  · linarith

theorem lt_profile_of_top {a : ℝ} (h : 16 / 5 < a) : 12 / 5 < profile a := by
  rw [profile, if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
  linarith

theorem profile_le_of_le {a : ℝ} (h₀ : 0 ≤ a) (h : a ≤ 14 / 5) : profile a ≤ 3 / 2 := by
  rcases le_or_gt a (6 / 5) with h' | h'
  · rw [profile_low h']
    linarith [(bend_mem (t := (a + 6 / 5) * (5 / 12)) ⟨by linarith, by linarith⟩).2]
  · rcases h.eq_or_lt with rfl | h''
    · rw [profile_high le_rfl (by norm_num)]; norm_num
    · linarith [profile_lt_of_mid h' h'']

theorem profile_core (hδ : δ ∈ Icc 0 portOffset) (i : Fin 6) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    if i = 3 ∨ i = 4 ∨ i = 5 then profile |coreX δ i t| < coreZ i t
    else profile |coreX δ i t| = coreZ i t := by
  obtain ⟨⟨⟨a1, a2⟩, -⟩, ⟨⟨b1, b2⟩, -⟩, ⟨⟨c1, c2⟩, -⟩, d1, d3, -⟩ := core_bounds δ ht
  obtain ⟨⟨e1, e2⟩, f1, f3, ⟨e3, -⟩, e5⟩ := leg_bounds hδ ht
  have := squareHalf_pos
  have hd := hδ.1
  have hleg : profile |coreX δ 4 t| < coreZ 4 t := by
    rw [abs_of_nonpos (by linarith)]
    rcases le_or_gt (-coreX δ 4 t) (6 / 5) with h | h
    · have := profile_le_of_le (a := -coreX δ 4 t) (by linarith) (by linarith)
      rcases e5 with e | e <;> linarith
    · linarith [profile_lt_of_mid h (by linarith)]
  obtain rfl | rfl | rfl | rfl | rfl | rfl := fin_six i <;> simp
  · rw [abs_of_nonpos (by linarith), profile_high (by linarith) (by linarith)]
    simp [coreX, coreZ]
    rw [show 5 / 2 * (-(2 / 5 * t) + -(-16 / 5) - 14 / 5) = 1 - t by ring, step_one_sub]
    ring
  · rw [profile_abs_low (abs_le.2 ⟨by linarith, b2⟩)]
    simp [coreX, coreZ]
    ring_nf
  · rw [abs_of_nonneg (by linarith), profile_high c1 c2]
    simp [coreX, coreZ]
    ring
  · have := profile_le_of_le (a := |coreX δ 3 t|) (abs_nonneg _) (by rw [d1]; norm_num)
    linarith
  · exact hleg
  · rwa [f1, f3, abs_neg]

/-- In the pants, the zeros of `z - profile |x|` in the plane lie on the first three arcs. -/
theorem exists_core_eq (δ : ℝ) {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ region) (h1 : v 1 = 0)
    (h2 : v 2 = profile |v 0|) :
    ∃ i, i ≠ 3 ∧ i ≠ 4 ∧ i ≠ 5 ∧ ∃ t ∈ Icc (0 : ℝ) 1, core δ i t = v := by
  obtain ⟨hn, hl, hr⟩ := mem_region.1 hv
  have e0 : ‖v‖ ^ 2 = v 0 ^ 2 + v 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, h1]
  have el := norm_sq_sub_leftCentre v
  have er := norm_sq_sub_rightCentre v
  rw [h1] at el er
  have hn' : v 0 ^ 2 + v 2 ^ 2 ≤ 16 := by nlinarith [norm_nonneg v]
  have hl' : 1 ≤ (v 0 + 2) ^ 2 + v 2 ^ 2 := by nlinarith [norm_nonneg (v - leftCentre)]
  have hr' : 1 ≤ (v 0 - 2) ^ 2 + v 2 ^ 2 := by nlinarith [norm_nonneg (v - rightCentre)]
  have hv' : v = planePoint (v 0) (v 2) := by
    ext j; fin_cases j <;> simp [h1]
  have hz := profile_pos (abs_nonneg (v 0))
  have ha : |v 0| ≤ 6 / 5 ∨ 14 / 5 ≤ |v 0| ∧ |v 0| ≤ 16 / 5 := by
    rcases le_or_gt |v 0| (6 / 5) with h | h
    · exact Or.inl h
    refine Or.inr ⟨?_, ?_⟩
    · by_contra h'
      have hm := profile_lt_of_mid h (not_le.1 h')
      rcases abs_cases (v 0) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h h' <;> nlinarith
    · by_contra h'
      have := lt_profile_of_top (not_le.1 h')
      nlinarith [sq_abs (v 0)]
  rcases ha with h | ⟨h, h'⟩
  · obtain ⟨l, u⟩ := abs_le.1 h
    refine ⟨1, by decide, by decide, by decide, (v 0 + 6 / 5) * (5 / 12),
      ⟨by linarith, by linarith⟩, ?_⟩
    rw [hv', core, planePoint_inj, h2, profile_abs_low h]
    simp [coreX, coreZ]
    ring
  · rw [profile_high h h'] at h2
    rcases abs_cases (v 0) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h h' h2
    · refine ⟨2, by decide, by decide, by decide, 5 / 2 * (v 0 - 14 / 5),
        ⟨by linarith, by linarith⟩, ?_⟩
      rw [hv', core, planePoint_inj, h2]
      simp [coreX, coreZ]
      ring
    · refine ⟨0, by decide, by decide, by decide, 5 / 2 * (v 0 + 16 / 5),
        ⟨by linarith, by linarith⟩, ?_⟩
      rw [hv', core, planePoint_inj, h2]
      simp [coreX, coreZ]
      rw [show 5 / 2 * (-v 0 - 14 / 5) = 1 - 5 / 2 * (v 0 + 16 / 5) by ring, step_one_sub]
      constructor <;> ring

/-- Near an inner point of one of the first three arcs the profile is smooth. -/
theorem contDiffAt_profile_abs (δ : ℝ) (i : Fin 6) (hi : i ≠ 3 ∧ i ≠ 4 ∧ i ≠ 5) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (fun x ↦ profile |x|) (coreX δ i t) := by
  obtain ⟨h0, h1⟩ := ht
  obtain rfl | rfl | rfl | rfl | rfl | rfl := fin_six i
  · refine (ContDiff.contDiffAt (f := fun x : ℝ ↦ 3 / 5 + 3 / 10 * (5 / 2 * (-x - 14 / 5)) +
      3 / 2 * step (5 / 2 * (-x - 14 / 5))) (by have := contDiff_step; fun_prop)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (a := (-16 / 5 : ℝ)) (b := -14 / 5)
      (by simp [coreX]; linarith) (by simp [coreX]; linarith)] with x hx
    rw [abs_of_neg (by linarith [hx.2]),
      profile_high (by linarith [hx.2]) (by linarith [hx.1])]
  · refine (ContDiff.contDiffAt (f := fun x : ℝ ↦ 3 / 5 + 9 / 5 * bend ((x + 6 / 5) * (5 / 12)))
      (by have := contDiff_bend; fun_prop)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (a := (-6 / 5 : ℝ)) (b := 6 / 5)
      (by simp [coreX]; linarith) (by simp [coreX]; linarith)] with x hx
    rw [profile_abs_low (abs_le.2 ⟨by linarith [hx.1], hx.2.le⟩)]
  · refine (ContDiff.contDiffAt (f := fun x : ℝ ↦ 3 / 5 + 3 / 10 * (5 / 2 * (x - 14 / 5)) +
      3 / 2 * step (5 / 2 * (x - 14 / 5))) (by have := contDiff_step; fun_prop)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (a := (14 / 5 : ℝ)) (b := 16 / 5)
      (by simp [coreX]; linarith) (by simp [coreX]; linarith)] with x hx
    rw [abs_of_pos (by linarith [hx.1]), profile_high hx.1.le hx.2.le]
  · exact absurd rfl hi.1
  · exact absurd rfl hi.2.1
  · exact absurd rfl hi.2.2

/-- On the unit circle about the centre of a hole the arcs' function has the sign of the height
above `3/5`. -/
theorem mul_pos_small {e w : ℝ} (h : e ^ 2 + w ^ 2 = 1) (hw : w ≠ 3 / 5) :
    0 < (w - profile (2 + e)) * (w - 3 / 5) := by
  have he : -1 ≤ e ∧ e ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hp := profile_pos (a := 2 + e) (by linarith)
  rcases le_or_gt w 0 with h0 | h0
  · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  rcases hw.lt_or_gt with h' | h'
  · refine mul_pos_of_neg_of_neg ?_ (by linarith)
    rcases le_or_gt e 0 with h'' | h''
    · have := lt_profile_of_low (a := 2 + e) (by linarith) (by nlinarith)
      linarith
    · have := lt_profile_of_high (a := 2 + e) (by nlinarith)
      linarith
  · refine mul_pos ?_ (by linarith)
    have := profile_lt_of_mid (a := 2 + e) (by nlinarith) (by nlinarith)
    linarith

/-- On the large circle the arcs' function has the sign of the height above `12/5`. -/
theorem mul_pos_large {x w : ℝ} (h : x ^ 2 + w ^ 2 = 1) (hw : w ≠ 3 / 5) :
    0 < (4 * w - profile (4 * |x|)) * (w - 3 / 5) := by
  have hp := profile_pos (a := 4 * |x|) (by positivity)
  have hx := sq_abs x
  rcases le_or_gt w 0 with h0 | h0
  · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  rcases hw.lt_or_gt with h' | h'
  · refine mul_pos_of_neg_of_neg ?_ (by linarith)
    have := lt_profile_of_top (a := 4 * |x|) (by nlinarith [abs_nonneg x])
    linarith
  · refine mul_pos ?_ (by linarith)
    have := profile_lt_top (a := 4 * |x|) (by positivity) (by nlinarith [abs_nonneg x])
    linarith

end Canon.RoundPants
