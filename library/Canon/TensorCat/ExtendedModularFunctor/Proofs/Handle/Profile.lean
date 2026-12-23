/-
The profiles of the space of a handle cobordism.
-/
import Canon.Lemmas.Analysis.Staircase
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The profiles of a handle

In coordinates `(w, v)` about the core of a handle, with `w ∈ (-2, 2)` the height and `v` in the
disc of radius `1/2`, the space of the handle is `w² ≥ 1/4 + K (‖v‖²)`, for a cutoff `K` which is
`-1/2` near the core and `0` near the rim.  The top is moved by scaling `w` away from `0` and
`v` towards the core where `K` varies; outside the handle only the height is scaled.

## Main definitions

* `BordismPresentation.ModularFunctor.cutoff`: the cutoff `K`.
* `BordismPresentation.ModularFunctor.topLevel`: the top, as a height, of the squared radius.
* `BordismPresentation.ModularFunctor.moveHeight`, `moveRadial`, `pushTime`: the moving of the
  top.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The cutoff of a handle as a function of the squared radius. -/
def cutoff (m : ℝ) : ℝ :=
  (Real.smoothTransition (16 * m - 1) - 1) / 2

/-- The cutoff is smooth. -/
theorem contDiff_cutoff : ContDiff ℝ ∞ cutoff :=
  ((Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).sub
    contDiff_const).div_const 2

/-- The cutoff takes values between `-1/2` and `0`. -/
theorem cutoff_mem (m : ℝ) : cutoff m ∈ Icc (-(1 / 2) : ℝ) 0 := by
  constructor
  · have := Real.smoothTransition.nonneg (16 * m - 1)
    simp only [cutoff]
    linarith
  · have := Real.smoothTransition.le_one (16 * m - 1)
    simp only [cutoff]
    linarith

/-- The cutoff vanishes from the squared radius `1/8`. -/
theorem cutoff_of_ge {m : ℝ} (h : 1 / 8 ≤ m) : cutoff m = 0 := by
  rw [cutoff, Real.smoothTransition.one_of_one_le (by linarith)]
  norm_num

/-- The cutoff is `-1/2` up to the squared radius `1/16`. -/
theorem cutoff_of_le {m : ℝ} (h : m ≤ 1 / 16) : cutoff m = -(1 / 2) := by
  rw [cutoff, Real.smoothTransition.zero_of_nonpos (by linarith)]
  norm_num

/-- The cutoff is monotone. -/
theorem monotone_cutoff : Monotone cutoff := fun x y h => by
  have := Real.smoothTransition.monotone (show 16 * x - 1 ≤ 16 * y - 1 by linarith)
  simp only [cutoff]
  linarith

/-- The cutoff takes the value `-1/4` at the squared radius of the glued discs. -/
theorem cutoff_glueSq : cutoff (3 / 32) = -(1 / 4) := by
  have h : Real.smoothTransition (1 / 2) = 1 / 2 := by
    have hp := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [Real.smoothTransition, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    field_simp
    norm_num
  rw [cutoff, show (16 : ℝ) * (3 / 32) - 1 = 1 / 2 by norm_num, h]
  norm_num

/-- The cutoff increases strictly between the squared radii `1/16` and `1/8`. -/
theorem exists_hasDerivAt_cutoff {m : ℝ} (h₀ : 1 / 16 < m) (h₁ : m < 1 / 8) :
    ∃ d > (0 : ℝ), HasDerivAt cutoff d m := by
  have hd := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
    (16 * m - 1)).hasDerivAt.comp m (((hasDerivAt_id m).const_mul 16).sub_const 1)
  refine ⟨_, ?_, (hd.sub_const 1).div_const 2⟩
  have := Real.deriv_smoothTransition_pos (t := 16 * m - 1) (by linarith) (by linarith)
  positivity

/-- The cutoff is at most `-1/4` exactly up to the squared radius of the glued discs. -/
theorem cutoff_le_iff {m : ℝ} : cutoff m ≤ -(1 / 4) ↔ m ≤ 3 / 32 := by
  refine ⟨fun h => le_of_not_gt fun hm => ?_, fun h => cutoff_glueSq ▸ monotone_cutoff h⟩
  set n := min m (1 / 9) with hn
  have hn' : (3 : ℝ) / 32 < n := lt_min hm (by norm_num)
  have hs : StrictMonoOn cutoff (Icc (3 / 32) (1 / 9)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_cutoff.continuous.continuousOn
      fun x hx => ?_
    rw [interior_Icc] at hx
    obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_cutoff (m := x) (by linarith [hx.1])
      (by linarith [hx.2])
    rwa [hd'.deriv]
  have h1 := hs (left_mem_Icc.2 (by norm_num)) ⟨hn'.le, min_le_right _ _⟩ hn'
  have h2 := monotone_cutoff (min_le_left m (1 / 9))
  rw [cutoff_glueSq] at h1
  rw [← hn] at h2
  linarith

/-- The cutoff is less than `-1/4` inside the glued discs. -/
theorem cutoff_lt_of_lt {m : ℝ} (h : m < 3 / 32) : cutoff m < -(1 / 4) := by
  set n := max m (1 / 14) with hn
  have hn' : n < 3 / 32 := max_lt h (by norm_num)
  have hs : StrictMonoOn cutoff (Icc (1 / 14) (3 / 32)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_cutoff.continuous.continuousOn
      fun x hx => ?_
    rw [interior_Icc] at hx
    obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_cutoff (m := x) (by linarith [hx.1])
      (by linarith [hx.2])
    rwa [hd'.deriv]
  have h1 := hs ⟨le_max_right m (1 / 14), hn'.le⟩ (right_mem_Icc.2 (by norm_num)) hn'
  rw [cutoff_glueSq] at h1
  exact (monotone_cutoff (le_max_left m (1 / 14))).trans_lt (hn ▸ h1)

/-- The weight of the radial moving, positive exactly where the cutoff varies. -/
def radialWeight (m : ℝ) : ℝ :=
  -cutoff m * (cutoff m + 1 / 2)

/-- The weight is smooth. -/
theorem contDiff_radialWeight : ContDiff ℝ ∞ radialWeight :=
  contDiff_cutoff.neg.mul (contDiff_cutoff.add contDiff_const)

/-- The weight takes values between `0` and `1`. -/
theorem radialWeight_mem (m : ℝ) : radialWeight m ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := cutoff_mem m
  constructor <;> simp only [radialWeight] <;> nlinarith

/-- The weight vanishes from the squared radius `1/8`. -/
theorem radialWeight_of_ge {m : ℝ} (h : 1 / 8 ≤ m) : radialWeight m = 0 := by
  simp [radialWeight, cutoff_of_ge h]

/-- The top of the space of the handle, from `0`, as a function of the squared radius: the
negative root of `w² = 1/4 + K m`, and `0` where there is none. -/
def topLevel (m : ℝ) : ℝ :=
  -√(1 / 4 + cutoff m)

/-- The top is at most `0` and at least `-1/2`. -/
theorem topLevel_mem (m : ℝ) : topLevel m ∈ Icc (-(1 / 2) : ℝ) 0 := by
  refine ⟨?_, neg_nonpos.2 (Real.sqrt_nonneg _)⟩
  have h : √(1 / 4 + cutoff m) ≤ 1 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith [(cutoff_mem m).2]
  simp only [topLevel]
  linarith

/-- The top is `-1/2` from the squared radius `1/8`. -/
theorem topLevel_of_ge {m : ℝ} (h : 1 / 8 ≤ m) : topLevel m = -(1 / 2) := by
  rw [topLevel, cutoff_of_ge h, add_zero, show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- The top is `0` exactly up to the squared radius of the glued discs. -/
theorem topLevel_eq_zero_iff {m : ℝ} : topLevel m = 0 ↔ m ≤ 3 / 32 := by
  rw [topLevel, neg_eq_zero, Real.sqrt_eq_zero', ← cutoff_le_iff]
  constructor <;> intro h <;> linarith

/-- A nonpositive height is in the space of the handle exactly when it is below the top. -/
theorem le_topLevel_iff {w m : ℝ} (hw : w ≤ 0) :
    w ≤ topLevel m ↔ 1 / 4 - w ^ 2 + cutoff m ≤ 0 := by
  rw [topLevel, le_neg, Real.sqrt_le_left (neg_nonneg.2 hw), neg_sq]
  constructor <;> intro h <;> linarith

/-- The scaling of heights away from `0`, fixed at `±2`. -/
def heightWeight (w : ℝ) : ℝ :=
  4 / 15 * (4 - w ^ 2)

/-- The moved height. -/
def moveHeight (φ w : ℝ) : ℝ :=
  w * (1 + φ * heightWeight w)

/-- The moved height is smooth. -/
theorem contDiff_moveHeight : ContDiff ℝ ∞ fun p : ℝ × ℝ => moveHeight p.1 p.2 :=
  contDiff_snd.mul (contDiff_const.add (contDiff_fst.mul
    (contDiff_const.mul (contDiff_const.sub (contDiff_snd.pow 2)))))

/-- Nothing moves at time `0`. -/
@[simp]
theorem moveHeight_zero (w : ℝ) : moveHeight 0 w = w := by
  simp [moveHeight]

/-- The height `-1/2` moves linearly. -/
theorem moveHeight_neg_half (φ : ℝ) : moveHeight φ (-(1 / 2)) = -(1 / 2) - φ / 2 := by
  simp only [moveHeight, heightWeight]
  ring

/-- The moved height is odd. -/
theorem moveHeight_neg (φ w : ℝ) : moveHeight φ (-w) = -moveHeight φ w := by
  simp only [moveHeight, heightWeight]
  ring

/-- For small times the factor of the height is positive and the heights stay in `(-2, 2)`. -/
theorem moveHeight_factor_pos {φ w : ℝ} (hφ : |φ| ≤ 1 / 8) (hw : |w| < 2) :
    0 < 1 + φ * heightWeight w ∧ |moveHeight φ w| < 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hφ
  have hw2 : w ^ 2 < 4 := by
    have := abs_lt.1 hw
    nlinarith
  have hf : 0 < 1 + φ * heightWeight w := by
    simp only [heightWeight]
    nlinarith [sq_nonneg w]
  refine ⟨hf, ?_⟩
  rw [moveHeight, abs_mul, abs_of_pos hf]
  have ha : 0 ≤ |w| := abs_nonneg w
  calc |w| * (1 + φ * heightWeight w)
      ≤ |w| * (1 + 1 / 8 * heightWeight w) := by
        refine mul_le_mul_of_nonneg_left ?_ ha
        have : 0 ≤ heightWeight w := by
          simp only [heightWeight]
          nlinarith
        nlinarith
    _ < 2 := by
        simp only [heightWeight]
        rw [← sq_abs w]
        nlinarith [mul_pos (sub_pos.2 hw) (show (0 : ℝ) < 1 - |w| * (2 + |w|) / 30 by nlinarith)]

/-- The factor by which points over the disc move towards the core. -/
def moveRadial (φ m : ℝ) : ℝ :=
  1 - φ * radialWeight m

/-- The radial factor is smooth. -/
theorem contDiff_moveRadial : ContDiff ℝ ∞ fun p : ℝ × ℝ => moveRadial p.1 p.2 :=
  contDiff_const.sub (contDiff_fst.mul (contDiff_radialWeight.comp contDiff_snd))

/-- Nothing moves radially at time `0`. -/
@[simp]
theorem moveRadial_zero (m : ℝ) : moveRadial 0 m = 1 := by
  simp [moveRadial]

/-- From the squared radius `1/8` nothing moves radially. -/
theorem moveRadial_of_ge (φ : ℝ) {m : ℝ} (h : 1 / 8 ≤ m) : moveRadial φ m = 1 := by
  simp [moveRadial, radialWeight_of_ge h]

/-- For small times the radial moving keeps the disc of squared radius `1/4`. -/
theorem moveRadial_sq_mul_lt {φ m : ℝ} (hφ : |φ| ≤ 1 / 8) (hm₀ : 0 ≤ m) (hm : m < 1 / 4) :
    moveRadial φ m ^ 2 * m < 1 / 4 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hφ
  rcases le_total (1 / 8) m with h | h
  · rw [moveRadial_of_ge φ h]
    linarith
  · obtain ⟨h3, h4⟩ := radialWeight_mem m
    have h5 : moveRadial φ m ∈ Icc (7 / 8 : ℝ) (9 / 8) := by
      constructor <;> simp only [moveRadial] <;> nlinarith
    calc moveRadial φ m ^ 2 * m ≤ (9 / 8) ^ 2 * (1 / 8) := by
          gcongr
          · linarith [h5.1]
          · exact h5.2
      _ < 1 / 4 := by norm_num

/-- At every point of the top the defining function decreases along the moving. -/
theorem exists_hasDerivAt_move_neg {w m : ℝ} (hw : |w| < 2)
    (h : 1 / 4 - w ^ 2 + cutoff m = 0) :
    ∃ d < (0 : ℝ), HasDerivAt
      (fun φ => 1 / 4 - moveHeight φ w ^ 2 + cutoff (moveRadial φ m ^ 2 * m)) d 0 := by
  have h₁ : HasDerivAt (fun φ => moveHeight φ w) (w * heightWeight w) 0 :=
    (((hasDerivAt_id (0 : ℝ)).mul_const (heightWeight w)).const_add 1).const_mul w |>.congr_deriv
      (by ring)
  have h₂ : HasDerivAt (fun φ => moveRadial φ m ^ 2 * m) (-(2 * m * radialWeight m)) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).mul_const (radialWeight m)).const_sub 1).pow 2).mul_const m
      |>.congr_deriv (by simp; ring)
  have hη : 0 < heightWeight w := by
    have := abs_lt.1 hw
    simp only [heightWeight]
    nlinarith
  obtain ⟨hb, -⟩ := radialWeight_mem m
  have hcd : HasDerivAt cutoff (deriv cutoff m) (moveRadial 0 m ^ 2 * m) := by
    rw [moveRadial_zero, one_pow, one_mul]
    exact ((contDiff_cutoff.differentiable (by simp)) m).hasDerivAt
  have hc : HasDerivAt (fun φ => cutoff (moveRadial φ m ^ 2 * m))
      (deriv cutoff m * -(2 * m * radialWeight m)) 0 :=
    HasDerivAt.comp (h₂ := cutoff) (0 : ℝ) hcd h₂
  refine ⟨_, ?_, (h₁.pow 2 |>.const_sub (1 / 4)).add hc⟩
  have hk : 0 ≤ deriv cutoff m := monotone_cutoff.deriv_nonneg
  simp only [moveHeight_zero, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  rcases eq_or_ne w 0 with rfl | hw0
  · have hK : cutoff m = -(1 / 4) := by linarith
    have hb' : 0 < radialWeight m := by
      rw [radialWeight, hK]
      norm_num
    have hm : 1 / 16 < m := lt_of_not_ge fun hm => by
      rw [cutoff_of_le hm] at hK
      norm_num at hK
    have hm' : m < 1 / 8 := lt_of_not_ge fun hm => by
      rw [cutoff_of_ge hm] at hK
      norm_num at hK
    obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_cutoff hm hm'
    rw [hd'.deriv]
    nlinarith [mul_pos (mul_pos hd hb') (show (0 : ℝ) < m by linarith)]
  · have h₄ : 0 < w ^ 2 * heightWeight w := mul_pos (by positivity) hη
    have h₅ : 0 ≤ deriv cutoff m * (2 * m * radialWeight m) := by
      rcases le_total m 0 with hm | hm
      · rw [radialWeight, cutoff_of_le (by linarith)]
        simp
      · positivity
    nlinarith

/-- The time of the moving of the top: the parameter near `0`, and at most `1/8` in absolute
value. -/
def pushTime (s : ℝ) : ℝ :=
  (⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ)) s * s

/-- The time is smooth. -/
theorem contDiff_pushTime : ContDiff ℝ ∞ pushTime :=
  (ContDiffBump.contDiff _).mul contDiff_id

/-- The time is the parameter near `0`. -/
theorem pushTime_of_abs_le {s : ℝ} (h : |s| ≤ 1 / 16) : pushTime s = s := by
  rw [pushTime, ContDiffBump.one_of_mem_closedBall _ (by simpa using h), one_mul]

/-- The time is at most `1/8`. -/
theorem abs_pushTime_le (s : ℝ) : |pushTime s| ≤ 1 / 8 := by
  set b : ContDiffBump (0 : ℝ) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  change |b s * s| ≤ 1 / 8
  rcases le_or_gt (1 / 8) |s| with h | h
  · rw [b.zero_of_le_dist (by simpa [b] using h), zero_mul, abs_zero]
    norm_num
  · rw [abs_mul, abs_of_nonneg b.nonneg]
    calc b s * |s| ≤ 1 * |s| := by gcongr; exact b.le_one
      _ ≤ 1 / 8 := by linarith

end BordismPresentation.ModularFunctor

end
