import Canon.Lemmas.Hyperbolic.Lobachevsky.Concavity
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Dominance.Defs
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Potential
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The translated boxes for an odd slope

For an odd slope the rates of the two linear phases over a translated box are odd quarter turns,
so a quarter turn is left over against the decay `4 π` of the kernel.  This suffices also over the
collar of the square, where the bound of the rate grows faster than `π |s|` by at most
`(7/10) |s|`.  Along the diagonal the two phases add up to a whole turn, and a shift by `5`
leaves everything below the threshold.

## Main results

* `WRT.FigureEightAsymptotics.envelope_neg_le_add_mul`: the bound on the collar.
* `WRT.FigureEightAsymptotics.exists_isShiftable_translated`: the translated boxes.
-/

noncomputable section

open Complex Set
open scoped Real

namespace WRT.FigureEightAsymptotics

open Hyperbolic (lobachevsky)

/-- The bound of the rate is even in the imaginary part. -/
theorem envelope_neg_right {x : ℝ} (hx : |x| ≤ π) (s : ℝ) : envelope x (-s) = envelope x s := by
  rw [envelope, envelope, height_neg ⟨abs_nonneg x, hx⟩, Real.sinh_neg, neg_sq]

/-- The tangent of the sine at `π/3` lies above it on `[0, π]`. -/
theorem sin_le_tangent {ψ : ℝ} (h₀ : 0 ≤ ψ) (h₁ : ψ ≤ π) :
    Real.sin ψ ≤ √3 / 2 + (ψ - π / 3) / 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, ψ = π / 3 + d := ⟨ψ - π / 3, by ring⟩
  rw [Real.sin_add, Real.sin_pi_div_three, Real.cos_pi_div_three, add_sub_cancel_left]
  have h3 : 0 ≤ √3 / 2 := by positivity
  rcases le_total 0 d with hd | hd
  · linarith [Real.sin_le hd, mul_le_of_le_one_right h3 (Real.cos_le_one d)]
  · have hs := Real.sin_ge_sub_cube (neg_nonneg.2 hd)
    rw [Real.sin_neg] at hs
    have hc := Real.cos_le_one_sub_mul_cos_sq
      (show |d| ≤ π by rw [abs_of_nonpos hd]; linarith [Real.pi_pos])
    have hπ : 0.2 ≤ 2 / π ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three, Real.pi_lt_d2]
    have hsq : (1.7 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
    have hd' : -d ≤ 1.05 := by linarith [Real.pi_lt_d2]
    have hc' : 0.2 * d ^ 2 ≤ 1 - Real.cos d := by
      nlinarith [mul_le_mul_of_nonneg_right hπ (sq_nonneg d)]
    have h4 : (0.85 : ℝ) * (0.2 * d ^ 2) ≤ √3 / 2 * (1 - Real.cos d) :=
      mul_le_mul (by linarith) hc' (by positivity) h3
    nlinarith [mul_le_mul_of_nonneg_right hd' (sq_nonneg d)]

/-- On the collar the bound of the rate grows by at most `(π + 69/100) |s|`. -/
theorem envelope_neg_le_add_mul {a : ℝ} (h₀ : 0 ≤ a) (h₁ : a ≤ 1 / 25) (s : ℝ) :
    envelope (-a) s ≤ envelope (-a) 0 + (π + 69 / 100) * |s| := by
  have hπ := Real.pi_gt_three
  rcases h₀.eq_or_lt with rfl | ha
  · simp only [neg_zero, envelope_of_nonneg le_rfl, height_zero_left, abs_zero, mul_zero, zero_add]
    nlinarith [abs_nonneg s]
  wlog hs : 0 ≤ s generalizing s with H
  · have := H (-s) (by linarith)
    rwa [envelope_neg_right (by rw [abs_neg, abs_of_pos ha]; linarith), abs_neg] at this
  rw [abs_of_nonneg hs]
  have hq : ∀ y : ℝ, 0 < a ^ 2 + Real.sinh y ^ 2 := fun y => by positivity
  have he : ∀ y, envelope (-a) y =
      height a y + 4 * a * (Real.log 2 + Real.log (a ^ 2 + Real.sinh y ^ 2) / 2) := fun y => by
    rw [envelope, abs_neg, abs_of_pos ha, neg_neg, max_eq_left ha.le, neg_sq,
      Real.log_mul two_ne_zero (Real.sqrt_ne_zero'.2 (hq y)), Real.log_sqrt (hq y).le]
  have hd : ∀ y : ℝ, HasDerivAt (fun v => envelope (-a) v - (π + 69 / 100) * v)
      (2 * arg (Complex.sin (a + y * I)) + 4 * a * (Real.sinh y * Real.cosh y) /
        (a ^ 2 + Real.sinh y ^ 2) - (π + 69 / 100)) y := fun y => by
    have h2 := (((((Real.hasDerivAt_sinh y).pow 2).const_add (a ^ 2)).log (hq y).ne').div_const
      2).const_add (Real.log 2) |>.const_mul (4 * a)
    have h := ((hasDerivAt_height_snd ha (by linarith) y).add h2).sub
      ((hasDerivAt_id y).const_mul (π + 69 / 100))
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => ?_)).congr_deriv ?_
    · simp [he v]
    · simp only [Pi.pow_apply]
      push_cast
      field_simp
  have hle : ∀ y : ℝ, 0 < y → 2 * arg (Complex.sin (a + y * I)) +
      4 * a * (Real.sinh y * Real.cosh y) / (a ^ 2 + Real.sinh y ^ 2) ≤ π + 69 / 100 := by
    intro y hy
    set z := Complex.sin (a + y * I) with hz
    set φ := arg z with hφ
    have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha (by linarith)
    have hca : 0 ≤ Real.cos a := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have hS : 0 < Real.sinh y := Real.sinh_pos_iff.2 hy
    have hre : z.re = Real.sin a * Real.cosh y := re_sin_add_mul_I a y
    have him : z.im = Real.cos a * Real.sinh y := im_sin_add_mul_I a y
    have hre0 : 0 < z.re := by rw [hre]; positivity
    have hφ0 : 0 ≤ φ := arg_nonneg_iff.2 (by rw [him]; positivity)
    have hφ1 : φ ≤ π / 2 := (abs_le.1 (abs_arg_le_pi_div_two_iff.2 hre0.le)).2
    have hz0 : z ≠ 0 := fun e => by simp [e] at hre0
    have h2φ : Real.sin (2 * φ) = 2 * (Real.sin a * Real.cos a) * (Real.sinh y * Real.cosh y) /
        (Real.sin a ^ 2 + Real.sinh y ^ 2) := by
      rw [Real.sin_two_mul, hφ, sin_arg, cos_arg hz0, ← normSq_sin_add_mul_I a y, ← hz,
        ← Complex.sq_norm, hre, him]
      field_simp
    -- the sine of the double argument controls the second term
    have hX : 0 ≤ Real.sinh y * Real.cosh y := by positivity
    have hsin2a : a * (1 - 2 / 3 * a ^ 2) ≤ Real.sin a * Real.cos a := by
      have := Real.sin_ge_sub_cube (show 0 ≤ 2 * a by linarith)
      rw [Real.sin_two_mul] at this
      linarith
    have hk : 2497 / 2500 * a ≤ Real.sin a * Real.cos a := by
      nlinarith [mul_le_mul_of_nonneg_left (show a ^ 2 ≤ 1 / 625 by nlinarith) ha.le]
    have hN : Real.sin a ^ 2 + Real.sinh y ^ 2 ≤ a ^ 2 + Real.sinh y ^ 2 := by
      nlinarith [Real.sin_le ha.le]
    have hterm : 4 * a * (Real.sinh y * Real.cosh y) / (a ^ 2 + Real.sinh y ^ 2) ≤
        5000 / 2497 * Real.sin (2 * φ) := by
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hN).trans ?_
      rw [h2φ, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right hk hX]
    have ht : Real.sin (2 * φ) ≤ √3 / 2 + (π - 2 * φ - π / 3) / 2 := by
      rw [← Real.sin_pi_sub]
      exact sin_le_tangent (by linarith) (by linarith)
    have h3 : √3 < 1.7321 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left ht (show (0 : ℝ) ≤ 5000 / 2497 by norm_num),
      Real.pi_lt_d4, Real.pi_gt_d4]
  have hmono : AntitoneOn (fun v => envelope (-a) v - (π + 69 / 100) * v) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [interior_Ici] at hy
    rw [(hd y).deriv]
    linarith [hle y hy]
  have := hmono self_mem_Ici hs hs
  simp only [mul_zero, sub_zero] at this
  linarith

/-- On the collar a long shift costs at most `(π + 2 a) |s| + 6/5`. -/
theorem envelope_neg_le_add {a : ℝ} (h₀ : 0 ≤ a) (h₁ : a ≤ 1 / 25) (s : ℝ) :
    envelope (-a) s ≤ envelope (-a) 0 + (π + 2 * a) * |s| + 6 / 5 := by
  rcases h₀.eq_or_lt with rfl | ha
  · simp only [neg_zero, envelope_of_nonneg le_rfl, height_zero_left, abs_zero, mul_zero, zero_add,
      add_zero]
    linarith
  have h := (abs_le.1 (abs_height_sub_le (x := a) ⟨h₀, by linarith [Real.pi_gt_three]⟩ s 0)).2
  rw [sub_zero] at h
  simp only [envelope, abs_neg, abs_of_pos ha, neg_neg, max_eq_left ha.le, neg_sq, Real.sinh_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_sq ha.le]
  set q := √(a ^ 2 + Real.sinh s ^ 2) with hq
  have hq0 : 0 < q := by positivity
  have h1 : q ≤ a + Real.exp |s| / 2 := by
    refine (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩
    have : |Real.sinh s| ≤ Real.exp |s| / 2 := by
      rw [Real.abs_sinh, Real.sinh_eq]; linarith [Real.exp_pos (-|s|)]
    nlinarith [sq_abs (Real.sinh s), abs_nonneg (Real.sinh s), Real.exp_pos |s|]
  have h2 : q ≤ a * ((1 + √(1 / (2 * a))) ^ 2 * Real.exp |s|) := by
    refine h1.trans ?_
    have hsq : a * √(1 / (2 * a)) ^ 2 = 1 / 2 := by
      rw [Real.sq_sqrt (by positivity)]; field_simp
    nlinarith [Real.one_le_exp (abs_nonneg s), mul_nonneg h₀ (Real.sqrt_nonneg (1 / (2 * a))),
      Real.exp_pos |s|]
  have h3 : Real.log (2 * q) - Real.log (2 * a) ≤ 2 * √(1 / (2 * a)) + |s| := by
    rw [← Real.log_div (by positivity) (by positivity), mul_div_mul_left _ _ two_ne_zero]
    refine (Real.log_le_log (by positivity) ((div_le_iff₀' ha).2 h2)).trans ?_
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + √(1 / (2 * a)) by positivity)
    push_cast
    linarith
  have h4 : a * √(1 / (2 * a)) ≤ 0.15 := by
    have hsq : (a * √(1 / (2 * a))) ^ 2 = a / 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp
    nlinarith [mul_nonneg h₀ (Real.sqrt_nonneg (1 / (2 * a)))]
  nlinarith [mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 4 * a by positivity), abs_nonneg s]

/-- The real rate of a coordinate on the collar is not positive. -/
theorem envelope_neg_zero_nonpos {a : ℝ} (h₀ : 0 ≤ a) (h₁ : a ≤ 1 / 25) :
    envelope (-a) 0 ≤ 0 := by
  rcases h₀.eq_or_lt with rfl | ha
  · simp [envelope_of_nonneg le_rfl, Hyperbolic.lobachevsky_zero]
  rw [envelope, abs_neg, abs_of_pos ha, neg_neg, max_eq_left ha.le, neg_sq, Real.sinh_zero,
    zero_pow two_ne_zero, add_zero, Real.sqrt_sq ha.le, height_zero_right]
  have hb := (Hyperbolic.lobachevsky_bounds ha (by linarith)).2
  have hl : Real.log (2 * a) ≤ -(3 * Real.log 2) := by
    have := Real.log_le_log (show 0 < 2 * a by linarith)
      (show 2 * a ≤ ((2 : ℝ) ^ 3)⁻¹ by norm_num; linarith)
    rw [Real.log_inv, Real.log_pow] at this
    push_cast at this
    linarith
  have hp : ∀ n : ℕ, n ≠ 0 → a ^ n ≤ a := fun n => pow_le_of_le_one h₀ (by linarith)
  nlinarith [hp 3 (by norm_num), hp 5 (by norm_num), hp 7 (by norm_num), Real.log_two_gt_d9,
    mul_le_mul_of_nonneg_left hl h₀]

/-- The real rate of a coordinate right of `π/2` is not positive. -/
theorem envelope_zero_nonpos {x : ℝ} (h₀ : π / 2 ≤ x) (h₁ : x ≤ π) : envelope x 0 ≤ 0 := by
  rw [envelope_of_nonneg (by linarith [Real.pi_pos]), height_zero_right]
  have := Hyperbolic.lobachevsky_nonneg (sub_nonneg.2 h₁) (by linarith)
  rw [Hyperbolic.lobachevsky_pi_sub] at this
  linarith

/-- Right of `0` the bound of the rate grows by at most `max (π - 2 x) 0` times `|s|`. -/
theorem envelope_le_add_mul {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ π) (s : ℝ) :
    envelope x s ≤ envelope x 0 + max (π - 2 * x) 0 * |s| := by
  rw [envelope_of_nonneg h₀, envelope_of_nonneg h₀]
  rcases le_total x (π / 2) with h | h
  · rw [max_eq_left (by linarith)]
    have := (abs_le.1 (abs_height_sub_le ⟨h₀, h⟩ s 0)).2
    rw [sub_zero] at this
    linarith
  · rw [max_eq_right (by linarith), zero_mul, add_zero, height_zero_right]
    have hlow := height_zero_le (x := π - x) ⟨sub_nonneg.2 h₁, by linarith⟩ s
    rw [Hyperbolic.lobachevsky_pi_sub, height_pi_sub ⟨h₀, h₁⟩] at hlow
    linarith

/-- A coordinate of the box is in the collar, with rate `≤ 0`, or right of `0`. -/
theorem box_coord {ρ x : ℝ} (hρ : ρ ≤ 1 / 25) (hx : x ∈ Icc (-ρ) (π / 2 + ρ)) :
    (x < 0 ∧ envelope x 0 ≤ 0 ∧
      (∀ s, envelope x s ≤ envelope x 0 + (π + 69 / 100) * |s|) ∧
      ∀ s, envelope x s ≤ envelope x 0 + (π + 2 * (1 / 25)) * |s| + 6 / 5) ∨
    (0 ≤ x ∧ envelope x 0 ≤ 2 * lobachevsky (π / 6) ∧
      ∀ s, envelope x s ≤ envelope x 0 + max (π - 2 * x) 0 * |s|) := by
  have hπ := Real.pi_gt_three
  rcases lt_or_ge x 0 with h | h
  · refine Or.inl ⟨h, ?_⟩
    obtain ⟨a, rfl⟩ : ∃ a, x = -a := ⟨-x, (neg_neg x).symm⟩
    have ha : a ≤ 1 / 25 := by linarith [hx.1]
    refine ⟨envelope_neg_zero_nonpos (by linarith) ha,
      envelope_neg_le_add_mul (by linarith) ha, fun s => ?_⟩
    linarith [envelope_neg_le_add (a := a) (by linarith) ha s,
      mul_le_mul_of_nonneg_right (show 2 * a ≤ 2 * (1 / 25) by linarith) (abs_nonneg s)]
  · refine Or.inr ⟨h, ?_, envelope_le_add_mul h (by linarith [hx.2])⟩
    rcases le_total x (π / 2) with h' | h'
    · rw [envelope_of_nonneg h, height_zero_right]
      linarith [Hyperbolic.lobachevsky_le_pi_div_six h h']
    · linarith [envelope_zero_nonpos h' (by linarith [hx.2]),
        Hyperbolic.lobachevsky_nonneg (show 0 ≤ π / 6 by positivity) (by linarith)]

/-- A rate at least `193/200` next to a coordinate of rate `≤ 0` needs a coordinate `≥ 69/200`. -/
theorem le_of_le_envelope {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ π) (h : 193 / 200 ≤ envelope x 0) :
    69 / 200 ≤ x ∧ x ≤ π / 2 := by
  have hx : x ≤ π / 2 := by
    by_contra hx
    linarith [envelope_zero_nonpos (not_le.1 hx).le h₁]
  refine ⟨?_, hx⟩
  by_contra hlt
  rw [not_le] at hlt
  rw [envelope_of_nonneg h₀, height_zero_right] at h
  have hπ := Real.pi_gt_three
  have hm := Hyperbolic.monotoneOn_lobachevsky ⟨h₀, by linarith⟩
    (show (69 / 200 : ℝ) ∈ Icc 0 (π / 6) from ⟨by norm_num, by linarith⟩) hlt.le
  have hb := (Hyperbolic.lobachevsky_bounds (show (0 : ℝ) < 69 / 200 by norm_num) (by norm_num)).2
  have hl : Real.log (2 * (69 / 200)) = -Real.log 2 + Real.log (1 + 19 / 50) := by
    rw [← Real.log_inv, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have := Real.le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 19 / 50 by norm_num)
  rw [hl] at hb
  linarith [Real.log_two_lt_d9]

/-- Two coordinates right of `0` with rate at least `193/200` have sum at least `1/8`. -/
theorem le_add_of_le_realRate {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : 193 / 200 ≤ envelope a 0 + envelope b 0) : 1 / 8 ≤ a + b := by
  by_contra hlt
  rw [not_le] at hlt
  rw [envelope_of_nonneg ha, envelope_of_nonneg hb, height_zero_right, height_zero_right] at h
  have hπ := Real.pi_gt_three
  have hm := Hyperbolic.monotoneOn_lobachevsky
    (show (a + b) / 2 ∈ Icc 0 (π / 6) from ⟨by linarith, by linarith⟩)
    (show (1 / 16 : ℝ) ∈ Icc 0 (π / 6) from ⟨by norm_num, by linarith⟩) (by linarith)
  have hmid := Hyperbolic.lobachevsky_add_le_two_mul_midpoint ha hb (by linarith)
  have hup := (Hyperbolic.lobachevsky_bounds (show (0 : ℝ) < 1 / 16 by norm_num) (by norm_num)).2
  rw [show (2 : ℝ) * (1 / 16) = ((2 : ℝ) ^ 3)⁻¹ by norm_num, Real.log_inv, Real.log_pow] at hup
  push_cast at hup
  linarith [Real.log_two_lt_d9]

/-- Where the real rate reaches `193/200`, a coordinate left of `0` puts the other one in
`[69/200, π/2]`, and otherwise the two have sum at least `1/8`. -/
theorem high_point {ρ : ℝ} {x : ℝ × ℝ} (hρ : ρ ≤ 1 / 25) (hx : x ∈ box ρ)
    (hθ : 193 / 200 ≤ realRate x) :
    (x.1 < 0 → 69 / 200 ≤ x.2 ∧ x.2 ≤ π / 2) ∧ (x.2 < 0 → 69 / 200 ≤ x.1 ∧ x.1 ≤ π / 2) ∧
      (0 ≤ x.1 → 0 ≤ x.2 → 1 / 8 ≤ x.1 + x.2) := by
  have hπ := Real.pi_gt_three
  rw [realRate] at hθ
  refine ⟨fun h => ?_, fun h => ?_, fun h1 h2 => le_add_of_le_realRate h1 h2 hθ⟩
  · obtain ⟨-, h0, -, -⟩ := (box_coord hρ hx.1).resolve_right fun e => absurd e.1 (not_le.2 h)
    rcases box_coord hρ hx.2 with ⟨-, h2, -, -⟩ | ⟨h2, -, -⟩
    · linarith
    · exact le_of_le_envelope h2 (by linarith [hx.2.2]) (by linarith)
  · obtain ⟨-, h0, -, -⟩ := (box_coord hρ hx.2).resolve_right fun e => absurd e.1 (not_le.2 h)
    rcases box_coord hρ hx.1 with ⟨-, h1, -, -⟩ | ⟨h1, -, -⟩
    · linarith
    · exact le_of_le_envelope h1 (by linarith [hx.1.2]) (by linarith)

/-- One coordinate segment: a quarter turn is left over. -/
theorem envelope_axis_le {ρ x c y : ℝ} (hρ : ρ ≤ 1 / 25) (hx : x ∈ Icc (-ρ) (π / 2 + ρ))
    (hc : |c| ≤ 5 * π / 2) :
    envelope x y + c * y - 4 * π * |y| ≤ envelope x 0 - (π / 2 - 69 / 100) * |y| ∧
      (0 ≤ x → envelope x y + c * y - 4 * π * |y| ≤ envelope x 0 - π / 2 * |y|) := by
  have hcy : c * y ≤ 5 * π / 2 * |y| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hc (abs_nonneg y))
  rcases box_coord hρ hx with ⟨hneg, -, h, -⟩ | ⟨hpos, -, h⟩
  · exact ⟨by linarith [h y], fun h0 => absurd h0 (not_le.2 hneg)⟩
  · have h' : max (π - 2 * x) 0 * |y| ≤ π * |y| :=
      mul_le_mul_of_nonneg_right (max_le (by linarith) Real.pi_pos.le) (abs_nonneg y)
    exact ⟨by linarith [h y, abs_nonneg y], fun _ => by linarith [h y]⟩

/-- The diagonal segment: it does not rise, and at height `5` it has dropped below `193/200`. -/
theorem envelope_diagonal_le {ρ : ℝ} {x : ℝ × ℝ} (hρ : ρ ≤ 1 / 25) (hx : x ∈ box ρ)
    (hθ : 193 / 200 ≤ realRate x) {τ s : ℝ} (hτ : 0 ≤ τ) (hs : |s| = τ) :
    envelope x.1 s + envelope x.2 s - 2 * π * τ ≤ realRate x ∧
      (τ = 5 → envelope x.1 s + envelope x.2 s - 2 * π * τ < 193 / 200) := by
  have hπ := Real.pi_gt_three
  have hπ' := Real.pi_lt_d2
  have h6 := Hyperbolic.lobachevsky_pi_div_six_lt
  obtain ⟨hl, hr, hsum⟩ := high_point hρ hx hθ
  rw [realRate] at hθ ⊢
  rcases box_coord hρ hx.1 with ⟨n1, z1, a1, b1⟩ | ⟨p1, z1, a1⟩ <;>
    rcases box_coord hρ hx.2 with ⟨n2, z2, a2, b2⟩ | ⟨p2, z2, a2⟩
  · linarith
  · obtain ⟨l, u⟩ := hl n1
    have e := a2 s
    rw [max_eq_left (by linarith), hs] at e
    have e1 := a1 s
    rw [hs] at e1
    refine ⟨by nlinarith, fun h5 => ?_⟩
    have e2 := b1 s
    rw [hs] at e2
    subst h5
    linarith
  · obtain ⟨l, u⟩ := hr n2
    have e := a1 s
    rw [max_eq_left (by linarith), hs] at e
    have e1 := a2 s
    rw [hs] at e1
    refine ⟨by nlinarith, fun h5 => ?_⟩
    have e2 := b2 s
    rw [hs] at e2
    subst h5
    linarith
  · have hs8 := hsum p1 p2
    have e : max (π - 2 * x.1) 0 + max (π - 2 * x.2) 0 ≤ 2 * π - 1 / 4 := by
      rcases max_cases (π - 2 * x.1) (0 : ℝ) with ⟨e, -⟩ | ⟨e, -⟩ <;>
        rcases max_cases (π - 2 * x.2) (0 : ℝ) with ⟨e', -⟩ | ⟨e', -⟩ <;>
        rw [e, e'] <;> linarith
    have e' := mul_le_mul_of_nonneg_right e hτ
    have c1 := a1 s
    have c2 := a2 s
    rw [hs] at c1 c2
    exact ⟨by linarith, fun h5 => by subst h5; linarith⟩

/-- **The translated boxes for an odd slope.** -/
theorem exists_isShiftable_translated {p : ℤ} {ρ θ ς : ℝ} (hp : Odd p) (hρ : ρ ≤ 1 / 25)
    (hθ : 193 / 200 ≤ θ) (hθς : θ < ς)
    (hstrip : ∀ x ∈ box ρ, θ ≤ realRate x → |(p : ℝ) * (x.2 - x.1)| ≤ 2 * π)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    ∃ (k l : ℤ) (v : ℝ × ℝ), IsShiftable p ρ θ ς
      (-(ε * p * π / 2) + (1 + ε) * π + 4 * π * k, ε * p * π / 2 + (1 - ε) * π + 4 * π * l)
      v ∅ := by
  have hπ := Real.pi_gt_three
  have hπ' := Real.pi_lt_d2
  obtain ⟨k, l, m, n, hm, hn, hmn, hodd, e1, e2⟩ := exists_quarterTurns p ε
  have hm1 : -5 ≤ m ∧ m ≤ 1 := ⟨(hodd hp hε).1, hm.2⟩
  have hn1 : -1 ≤ n ∧ n ≤ 5 := ⟨(hodd hp hε).2, hn.2⟩
  have hmR : (-5 : ℝ) ≤ m ∧ (m : ℝ) ≤ 1 := ⟨by exact_mod_cast hm1.1, by exact_mod_cast hm1.2⟩
  have hnR : (-1 : ℝ) ≤ n ∧ (n : ℝ) ≤ 5 := ⟨by exact_mod_cast hn1.1, by exact_mod_cast hn1.2⟩
  obtain ⟨σ, hσ, hκ⟩ : ∃ σ : ℝ, |σ| = 1 ∧ π / 2 * (m : ℝ) + π / 2 * n = 2 * π * σ := by
    rcases hmn with e | e <;> rw [← mul_add, ← Int.cast_add, e]
    · exact ⟨1, abs_one, by push_cast; ring⟩
    · exact ⟨-1, by simp, by push_cast; ring⟩
  refine ⟨k, l, (-(σ * 5), -(σ * 5)), ?_⟩
  rw [e1, e2]
  have axes : ∀ x ∈ box ρ, θ ≤ realRate x → ∀ y : ℝ,
      (shiftedBound p (π / 2 * m, π / 2 * n) x (y, 0) - 4 * π * |y| ≤
          realRate x - (π / 2 - 69 / 100) * |y| ∧
        shiftedBound p (π / 2 * m, π / 2 * n) x (0, y) - 4 * π * |y| ≤
          realRate x - (π / 2 - 69 / 100) * |y|) ∧
      (0 ≤ x.1 → shiftedBound p (π / 2 * m, π / 2 * n) x (y, 0) - 4 * π * |y| ≤
        realRate x - π / 2 * |y|) ∧
      (0 ≤ x.2 → shiftedBound p (π / 2 * m, π / 2 * n) x (0, y) - 4 * π * |y| ≤
        realRate x - π / 2 * |y|) := by
    intro x hx hθx y
    obtain ⟨l', u'⟩ := abs_le.1 (hstrip x hx hθx)
    have m1 : π / 2 * (m : ℝ) ≤ π / 2 * 1 := mul_le_mul_of_nonneg_left hmR.2 (by linarith)
    have m2 : π / 2 * -5 ≤ π / 2 * (m : ℝ) := mul_le_mul_of_nonneg_left hmR.1 (by linarith)
    have n1 : π / 2 * (n : ℝ) ≤ π / 2 * 5 := mul_le_mul_of_nonneg_left hnR.2 (by linarith)
    have n2 : π / 2 * -1 ≤ π / 2 * (n : ℝ) := mul_le_mul_of_nonneg_left hnR.1 (by linarith)
    obtain ⟨f1, f1'⟩ := envelope_axis_le (y := y) hρ hx.1
      (c := π + p * (x.2 - x.1) / 2 + π / 2 * m) (abs_le.2 ⟨by linarith, by linarith⟩)
    obtain ⟨f2, f2'⟩ := envelope_axis_le (y := y) hρ hx.2
      (c := π / 2 * n - (π + p * (x.2 - x.1) / 2)) (abs_le.2 ⟨by linarith, by linarith⟩)
    simp only [shiftedBound, potentialBound, realRate]
    exact ⟨⟨by linarith, by linarith⟩, fun h => by linarith [f1' h],
      fun h => by linarith [f2' h]⟩
  have diag : ∀ x τ : _, shiftedBound p (π / 2 * m, π / 2 * n) x
      (τ • ((-(σ * 5), -(σ * 5)) : ℝ × ℝ)) =
      envelope x.1 (-(σ * (5 * τ))) + envelope x.2 (-(σ * (5 * τ))) - 2 * π * (5 * τ) := by
    intro x τ
    have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self σ, hσ, one_mul]
    simp only [shiftedBound, potentialBound, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [show τ * -(σ * 5) = -(σ * (5 * τ)) by ring]
    linear_combination (-(σ * (5 * τ))) * hκ - 10 * π * τ * hσ2
  refine ⟨fun x hx hxθ y _ => ?_, fun x hx hθx y hy => ?_, fun x hx hxθ τ hτ => ?_,
    fun x hx hθx _ => ?_⟩
  · obtain ⟨⟨a1, a2⟩, -⟩ := axes x hx hxθ.ge y
    rw [hxθ] at a1 a2
    have := mul_nonneg (show 0 ≤ π / 2 - 69 / 100 by linarith) (abs_nonneg y)
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨⟨a1, a2⟩, b1, b2⟩ := axes x hx hθx y
    rw [hy, mul_one] at a1 a2 b1 b2
    have h6 := Hyperbolic.lobachevsky_pi_div_six_lt
    have hR : realRate x ≤ 4 * lobachevsky (π / 6) ∧
        (x.1 < 0 → realRate x ≤ 2 * lobachevsky (π / 6)) ∧
        (x.2 < 0 → realRate x ≤ 2 * lobachevsky (π / 6)) := by
      have h60 := Hyperbolic.lobachevsky_nonneg (show 0 ≤ π / 6 by positivity) (by linarith)
      rw [realRate]
      rcases box_coord hρ hx.1 with ⟨n1, z1, -, -⟩ | ⟨p1, z1, -⟩ <;>
        rcases box_coord hρ hx.2 with ⟨n2, z2, -, -⟩ | ⟨p2, z2, -⟩ <;>
        exact ⟨by linarith, fun _ => by linarith, fun _ => by linarith⟩
    rw [hy, mul_one]
    constructor
    · rcases lt_or_ge x.1 0 with h | h
      · linarith [hR.2.1 h]
      · linarith [b1 h, hR.1]
    · rcases lt_or_ge x.2 0 with h | h
      · linarith [hR.2.2 h]
      · linarith [b2 h, hR.1]
  · rw [diag]
    have h5 : 0 ≤ 5 * τ := mul_nonneg (by norm_num) hτ.1
    have := (envelope_diagonal_le hρ hx (hθ.trans hxθ.ge) h5 (s := -(σ * (5 * τ)))
      (by rw [abs_neg, abs_mul, hσ, one_mul, abs_of_nonneg h5])).1
    linarith
  · have hd := diag x 1
    rw [one_smul] at hd
    rw [hd]
    have := (envelope_diagonal_le hρ hx (hθ.trans hθx) (τ := 5 * 1) (by norm_num)
      (s := -(σ * (5 * 1))) (by rw [abs_neg, abs_mul, hσ, one_mul]; norm_num)).2 (by norm_num)
    exact (this.trans_le hθ).trans hθς

end WRT.FigureEightAsymptotics

end
