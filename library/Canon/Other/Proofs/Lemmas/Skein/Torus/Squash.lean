import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A bounded increasing function that is the identity near zero

`squash` is smooth, has positive derivative, is the identity on `[-1, 1]` and takes values in
`(-3, 3)`. It brings all of space into a small window of the thickened torus without changing the
unit cube.
-/

noncomputable section

open Real Set Filter
open scoped Topology ContDiff

namespace Canon.Skein.Torus

/-- The weight of the identity in `squash`. -/
def squashWeight (x : ℝ) : ℝ := smoothTransition ((4 - x ^ 2) / 3)

/-- The bounded part of `squash`. -/
def squashTail (x : ℝ) : ℝ := 3 * x / √(1 + x ^ 2)

/-- A smooth increasing function with values in `(-3, 3)` that is the identity on `[-1, 1]`. -/
def squash (x : ℝ) : ℝ := squashWeight x * x + (1 - squashWeight x) * squashTail x

lemma contDiff_squashWeight : ContDiff ℝ ∞ squashWeight :=
  smoothTransition.contDiff.comp (by fun_prop)

lemma contDiff_squashTail : ContDiff ℝ ∞ squashTail :=
  (contDiff_const.mul contDiff_id).div
    ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun x => by
      simp only [id]; positivity) fun x => by positivity

lemma contDiff_squash : ContDiff ℝ ∞ squash :=
  (contDiff_squashWeight.mul contDiff_id).add
    ((contDiff_const.sub contDiff_squashWeight).mul contDiff_squashTail)

lemma squashWeight_eq_one {x : ℝ} (hx : |x| ≤ 1) : squashWeight x = 1 :=
  smoothTransition.one_of_one_le (by nlinarith [sq_abs x, abs_nonneg x])

lemma squash_eq_self {x : ℝ} (hx : |x| ≤ 1) : squash x = x := by
  simp [squash, squashWeight_eq_one hx]

lemma squashTail_abs_lt (x : ℝ) : |squashTail x| < 3 := by
  have hs : (0 : ℝ) < √(1 + x ^ 2) := by positivity
  rw [squashTail, abs_div, abs_of_pos hs, div_lt_iff₀ hs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 3), mul_lt_mul_iff_of_pos_left (by norm_num),
    ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)

lemma squash_abs_lt (x : ℝ) : |squash x| < 3 := by
  have h0 := smoothTransition.nonneg ((4 - x ^ 2) / 3)
  have h1 := smoothTransition.le_one ((4 - x ^ 2) / 3)
  rw [show smoothTransition ((4 - x ^ 2) / 3) = squashWeight x from rfl] at h0 h1
  by_cases hw : squashWeight x = 0
  · simp [squash, hw, squashTail_abs_lt]
  · have hx : x ^ 2 < 4 := by
      by_contra hc
      exact hw (smoothTransition.zero_of_nonpos (by linarith))
    have ha : |x| < 3 := abs_lt_of_sq_lt_sq (by linarith) (by norm_num)
    have hb := squashTail_abs_lt x
    obtain ⟨a1, a2⟩ := abs_lt.1 ha
    obtain ⟨b1, b2⟩ := abs_lt.1 hb
    rcases eq_or_lt_of_le h1 with he | he
    · simp [squash, he, ha]
    · rw [squash, abs_lt]
      constructor <;>
        nlinarith [mul_le_mul_of_nonneg_left a1.le h0, mul_le_mul_of_nonneg_left a2.le h0,
          mul_lt_mul_of_pos_left b1 (sub_pos.2 he), mul_lt_mul_of_pos_left b2 (sub_pos.2 he)]

lemma deriv_squashTail_pos (x : ℝ) : 0 < deriv squashTail x := by
  have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have h : HasDerivAt (fun y : ℝ => √(1 + y ^ 2)) (2 * x / (2 * √(1 + x ^ 2))) x := by
    simpa using (((hasDerivAt_id x).pow 2).const_add 1).sqrt hpos.ne'
  have hd : HasDerivAt squashTail
      ((3 * √(1 + x ^ 2) - 3 * x * (2 * x / (2 * √(1 + x ^ 2)))) / √(1 + x ^ 2) ^ 2) x := by
    have := ((hasDerivAt_id x).const_mul 3).fun_div h (by positivity)
    simp only [id, mul_one] at this
    exact this
  rw [hd.deriv]
  have hs : (0 : ℝ) < √(1 + x ^ 2) := by positivity
  have e : 3 * √(1 + x ^ 2) - 3 * x * (2 * x / (2 * √(1 + x ^ 2))) = 3 / √(1 + x ^ 2) := by
    have := Real.mul_self_sqrt hpos.le
    field_simp
    linear_combination this
  rw [e]
  positivity

lemma deriv_squash_pos (x : ℝ) : 0 < deriv squash x := by
  have hw : HasDerivAt squashWeight (deriv smoothTransition ((4 - x ^ 2) / 3) * (-(2 * x) / 3)) x :=
    ((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp x
      (by simpa using (((hasDerivAt_id x).pow 2).const_sub 4).div_const 3)
  have hg : HasDerivAt squashTail (deriv squashTail x) x :=
    (contDiff_squashTail.differentiable (by simp) x).hasDerivAt
  have hd : HasDerivAt squash
      (deriv smoothTransition ((4 - x ^ 2) / 3) * (-(2 * x) / 3) * (x - squashTail x) +
        (squashWeight x + (1 - squashWeight x) * deriv squashTail x)) x :=
    ((hw.mul (hasDerivAt_id x)).add ((hw.const_sub 1).mul hg)).congr_deriv (by
      simp only [id, mul_one]; ring)
  rw [hd.deriv]
  have hst : 0 ≤ deriv smoothTransition ((4 - x ^ 2) / 3) := smoothTransition.monotone.deriv_nonneg
  have h0 : 0 ≤ squashWeight x := smoothTransition.nonneg _
  have h1 : squashWeight x ≤ 1 := smoothTransition.le_one _
  have hpos : 0 < squashWeight x + (1 - squashWeight x) * deriv squashTail x := by
    rcases eq_or_lt_of_le h1 with he | he
    · rw [he]; simp
    · linarith [mul_pos (sub_pos.2 he) (deriv_squashTail_pos x)]
  have hterm : 0 ≤ deriv smoothTransition ((4 - x ^ 2) / 3) * (-(2 * x) / 3) *
      (x - squashTail x) := by
    by_cases hx : x ^ 2 ≤ 4
    · have hs : (0 : ℝ) < √(1 + x ^ 2) := by positivity
      have h3 : √(1 + x ^ 2) ≤ 3 := by rw [Real.sqrt_le_left] <;> linarith
      have key : 0 ≤ (-(2 * x) / 3) * (x - squashTail x) := by
        rw [show (-(2 * x) / 3) * (x - squashTail x) =
          2 * x ^ 2 * (3 - √(1 + x ^ 2)) / (3 * √(1 + x ^ 2)) by rw [squashTail]; field_simp; ring]
        exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
      rw [mul_assoc]
      exact mul_nonneg hst key
    · have hz : deriv smoothTransition ((4 - x ^ 2) / 3) = 0 := by
        have he : smoothTransition =ᶠ[𝓝 ((4 - x ^ 2) / 3)] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds (show (4 - x ^ 2) / 3 < 0 by linarith [not_le.1 hx])]
            with y (hy : y < 0)
          exact smoothTransition.zero_of_nonpos hy.le
        rw [he.deriv_eq, deriv_const]
      simp [hz]
  linarith

lemma squash_injective : Function.Injective squash :=
  (strictMono_of_deriv_pos deriv_squash_pos).injective

lemma deriv_squash_eq_one {x : ℝ} (hx : |x| < 1) : deriv squash x = 1 := by
  have he : squash =ᶠ[𝓝 x] id := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with y (hy : |y| < 1)
    exact squash_eq_self hy.le
  rw [he.deriv_eq]; simp

end Canon.Skein.Torus
