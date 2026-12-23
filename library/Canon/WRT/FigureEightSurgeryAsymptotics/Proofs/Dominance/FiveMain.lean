/-
The shift through the saddle for the slope five.
-/
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Dominance.FiveSet
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Dominance.Translated
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Saddle

/-!
# The shift through the saddle for the slope five

Over the square the bound is concave in the real and convex in the imaginary parts, so the saddle
is the strict top.  Over the four parts of the collar the bound falls linearly along the segment
of the shift, from rough bounds of the imaginary parts of the saddle.

## Main results

* `WRT.FigureEightAsymptotics.Five.isShiftable_main`: the field `main` of the dominance.
-/

noncomputable section

open Complex Set
open scoped Real

namespace WRT.FigureEightAsymptotics

/-- Over `(0, π/2)` the height grows at most quadratically, with the coefficient `1/x - x/3`,
which bounds the cotangent. -/
theorem height_le_add_sq {x : ℝ} (h₀ : 0 < x) (h₁ : x ≤ π / 2) (s : ℝ) :
    height x s ≤ height x 0 + (1 / x - x / 3) * s ^ 2 := by
  have hπ := Real.pi_pos
  have hπ' := Real.pi_lt_d2
  have hx : x < π := by linarith
  wlog hs : 0 ≤ s generalizing s with H
  · have := H (-s) (by linarith)
    rwa [height_neg ⟨h₀.le, hx.le⟩, neg_sq] at this
  have hsin := Real.sin_pos_of_pos_of_lt_pi h₀ hx
  have hcos : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h₁⟩
  have hk0 : 0 ≤ 1 / x - x / 3 := by
    rw [sub_nonneg, div_le_div_iff₀ (by norm_num) h₀]
    nlinarith
  have hcot : ∀ u : ℝ, (Complex.cot (x + u * I)).re ≤ 1 / x - x / 3 := fun u => by
    rw [re_cot_add_mul_I, div_le_iff₀ (by positivity)]
    have hc : Real.cos x ≤ (1 / x - x / 3) * Real.sin x := by
      have h8 : (1 / x - x / 3) * (x - x ^ 3 / 6) ≤ (1 / x - x / 3) * Real.sin x :=
        mul_le_mul_of_nonneg_left (Real.sin_ge_sub_cube h₀.le) hk0
      have h9 : (1 / x - x / 3) * (x - x ^ 3 / 6) = 1 - x ^ 2 / 2 + x ^ 4 / 18 := by
        field_simp; ring
      have h11 := Real.cos_bound (x := x / 2) (by rw [abs_of_pos (by positivity)]; linarith)
      rw [abs_of_pos (by positivity : 0 < x / 2)] at h11
      obtain ⟨-, h13⟩ := abs_le.1 h11
      have h14 : Real.cos x = 2 * Real.cos (x / 2) ^ 2 - 1 := by
        rw [← Real.cos_two_mul]; ring_nf
      have h15 : 0 ≤ Real.cos (x / 2) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      have h16 : Real.cos (x / 2) ≤ 1 - x ^ 2 / 8 + x ^ 4 * (5 / 1536) := by linarith
      have h17 := mul_le_mul_of_nonneg_left (show x ^ 2 ≤ 3 by nlinarith) (pow_nonneg h₀.le 6)
      nlinarith [mul_le_mul h16 h16 h15 (by linarith), pow_pos h₀ 4, pow_pos h₀ 6]
    nlinarith [mul_le_mul_of_nonneg_left hc hsin.le, mul_nonneg hk0 (sq_nonneg (Real.sinh u))]
  have harg : AntitoneOn (fun u : ℝ => arg (Complex.sin (x + u * I)) - (1 / x - x / 3) * u)
      (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (f' := fun u => (Complex.cot (x + u * I)).re - (1 / x - x / 3))
      (((continuous_arg_sin h₀ hx).sub (by fun_prop)).continuousOn) (fun u _ => ?_)
      fun u _ => sub_nonpos.2 (hcot u)
    exact ((hasDerivAt_arg_sin h₀ hx u).sub
      (((hasDerivAt_id u).const_mul _).congr_deriv (mul_one _))).hasDerivWithinAt
  have h0 : arg (Complex.sin ((x : ℂ) + ((0 : ℝ) : ℂ) * I)) = 0 := by
    simp [← ofReal_sin, arg_ofReal_of_nonneg hsin.le]
  have hd : ∀ u : ℝ, HasDerivAt (fun v => height x v - (1 / x - x / 3) * v ^ 2)
      (2 * (arg (Complex.sin (x + u * I)) - (1 / x - x / 3) * u)) u := fun u =>
    ((hasDerivAt_height_snd h₀ hx u).sub ((hasDerivAt_pow 2 u).const_mul _)).congr_deriv
      (by simp; ring)
  have hmono : AntitoneOn (fun v => height x v - (1 / x - x / 3) * v ^ 2) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun u _ => (hd u).continuousAt.continuousWithinAt)
      (fun u _ => (hd u).hasDerivWithinAt) fun u hu => ?_
    rw [interior_Ici] at hu
    have := harg self_mem_Ici (mem_Ici.2 (le_of_lt hu)) (le_of_lt hu)
    simp only [h0, mul_zero, sub_zero] at this
    linarith
  have := hmono self_mem_Ici hs hs
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero] at this
  linarith

namespace Five

open Hyperbolic (lobachevsky)

variable {α β : ℂ} {x : ℝ × ℝ}

/-- Over the box an envelope grows by at most `(π + 69/100) |s|`. -/
theorem envelope_le_add {x : ℝ} (hx : x ∈ Icc (-(1 / 25)) (π / 2 + 1 / 25)) (s : ℝ) :
    envelope x s ≤ envelope x 0 + (π + 69 / 100) * |s| := by
  have hπ := Real.pi_gt_three
  rcases box_coord le_rfl hx with ⟨-, -, h, -⟩ | ⟨h₀, -, h⟩
  · exact h s
  · refine (h s).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (abs_nonneg s)))
    exact max_le (by linarith) (by linarith)

/-- The segments in the coordinate directions fall at least like `(π - 69/100) |y|`. -/
theorem shiftedBound_axes_le (hx : x ∈ box (1 / 25)) (h : 193 / 200 ≤ realRate x) (y : ℝ) :
    shiftedBound 5 0 x (y, 0) - 4 * π * |y| ≤ realRate x - (π - 69 / 100) * |y| ∧
      shiftedBound 5 0 x (0, y) - 4 * π * |y| ≤ realRate x - (π - 69 / 100) * |y| := by
  obtain ⟨l, u⟩ := abs_le.1 (abs_sub_le hx h)
  push_cast at l u
  have hc : |π + ((5 : ℤ) : ℝ) * (x.2 - x.1) / 2| ≤ 2 * π := by
    push_cast
    exact abs_le.2 ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcy : |(π + ((5 : ℤ) : ℝ) * (x.2 - x.1) / 2) * y| ≤ 2 * π * |y| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hc (abs_nonneg y)
  obtain ⟨c1, c2⟩ := abs_le.1 hcy
  have e1 := envelope_le_add hx.1 y
  have e2 := envelope_le_add hx.2 y
  simp only [shiftedBound, potentialBound, realRate, Prod.fst_zero, Prod.snd_zero, zero_mul,
    add_zero]
  constructor <;> linarith

/-- Over the closed square the saddle is the strict top. -/
theorem shiftedBound_lt_of_square (hs : IsSaddle 5 α β) (h1 : x.1 ∈ Icc 0 (π / 2))
    (h2 : x.2 ∈ Icc 0 (π / 2)) (hne : x ≠ (α.re, β.re)) :
    shiftedBound 5 0 x (α.im, β.im) < (potential 5 α β).re := by
  have hπ := Real.pi_pos
  obtain ⟨a0, a1⟩ := hs.re_mem_left
  obtain ⟨b0, b1⟩ := hs.re_mem_right
  set F := fun z : ℝ × ℝ => potentialBound 5 z.1 z.2 α.im β.im with hF
  have hF₀ : F (α.re, β.re) = (potential 5 α β).re :=
    (re_potential 5 a0 (by linarith) b0 (by linarith)).symm
  have hopen : ∀ z : ℝ × ℝ, z.1 ∈ Ioo 0 (π / 2) → z.2 ∈ Ioo 0 (π / 2) → z ≠ (α.re, β.re) →
      F z < (potential 5 α β).re := fun z hz1 hz2 hz => by
    have h := hs.re_potential_lt_of_ne hz1 hz2 hz
    rw [re_potential 5 (by simpa using hz1.1) (by simpa using hz1.2.trans (by linarith))
      (by simpa using hz2.1) (by simpa using hz2.2.trans (by linarith))] at h
    simpa [hF] using h
  have hshift : shiftedBound 5 0 x (α.im, β.im) = F x := by simp [shiftedBound, hF]
  rw [hshift]
  by_contra hge
  push Not at hge
  have hmid := (strictConcaveOn_potentialBound 5 α.im β.im).2 (x := x) (y := (α.re, β.re))
    ⟨h1, h2⟩ ⟨⟨a0.le, a1.le⟩, ⟨b0.le, b1.le⟩⟩ hne
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hmid
  have hm := hopen ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (α.re, β.re))
    ⟨by simp; linarith [h1.1], by simp; linarith [h1.2]⟩
    ⟨by simp; linarith [h2.1], by simp; linarith [h2.2]⟩
    fun e => hne (by
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp at e1 e2
      exact Prod.ext (by simp; linarith) (by simp; linarith))
  simp only [hF] at hm hge hF₀ hmid
  linarith

/-- The bounds of the imaginary parts and of the value of a saddle that `main` uses. -/
def HasBounds (α β : ℂ) : Prop :=
  α.im ∈ Icc (-71 / 100) (-67 / 100) ∧ β.im ∈ Icc (1 / 100) (4 / 100) ∧
    49 / 50 ≤ (potential 5 α β).re

/-- The bound along the segment of a shift. -/
theorem shiftedBound_smul (x : ℝ × ℝ) (τ s t : ℝ) :
    shiftedBound 5 0 x (τ • (s, t)) = envelope x.1 (τ * s) + envelope x.2 (τ * t) -
      τ * ((π + 5 * (x.2 - x.1) / 2) * (t - s)) := by
  simp [shiftedBound, potentialBound]
  ring

/-- Over `[1/3, π/4]` the envelope along a segment grows at most linearly, by the quadratic
bound. -/
theorem envelope_mul_le {a : ℝ} (ha : a ∈ Icc (1 / 3) (π / 4)) (u : ℝ) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    envelope a (τ * u) ≤ envelope a 0 + τ * ((1 / a - a / 3) * u ^ 2) := by
  have hπ := Real.pi_lt_d2
  have ha0 : 0 < a := by linarith [ha.1]
  have hk : 0 ≤ 1 / a - a / 3 := by
    rw [sub_nonneg, div_le_div_iff₀ (by norm_num) ha0]
    nlinarith [ha.2]
  rw [envelope_of_nonneg ha0.le, envelope_of_nonneg ha0.le]
  refine (height_le_add_sq ha0 (by linarith [ha.2, Real.pi_pos]) (τ * u)).trans
    (add_le_add le_rfl ?_)
  calc (1 / a - a / 3) * (τ * u) ^ 2 = τ * τ * ((1 / a - a / 3) * u ^ 2) := by ring
    _ ≤ τ * ((1 / a - a / 3) * u ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hτ.1 hτ.2)
        (mul_nonneg hk (sq_nonneg u))

/-- The slope with the second coordinate below `0`: it is convex in the first coordinate and
negative at both ends. -/
theorem below_slope_le {a s t : ℝ} (ha : a ∈ Icc (1 / 3) (3927 / 5000))
    (hs : s ∈ Icc (67 / 100) (71 / 100)) (ht : t ∈ Icc (1 / 100) (4 / 100)) :
    (1 - a ^ 2 / 3) * (138 / 100 * s - 4757 / 10000) + 69 / 100 * (a * t) +
      a * (5 * a / 2 + 5 / 160) * (s + t) - 31415 / 10000 * (a * s) + 5 / 100 * a ≤ 0 := by
  obtain ⟨a0, a1⟩ := ha
  obtain ⟨s0, s1⟩ := hs
  obtain ⟨t0, t1⟩ := ht
  have e0 : 26 / 27 * (138 / 100 * s - 4757 / 10000) + 69 / 300 * t +
      1 / 3 * (5 / 6 + 5 / 160) * (s + t) - 31415 / 30000 * s + 5 / 300 ≤ 0 := by linarith
  have e1 : (1 - (3927 / 5000) ^ 2 / 3) * (138 / 100 * s - 4757 / 10000) +
      69 / 100 * (3927 / 5000) * t + 3927 / 5000 * (5 * (3927 / 5000) / 2 + 5 / 160) * (s + t) -
      31415 / 10000 * (3927 / 5000) * s + 5 / 100 * (3927 / 5000) ≤ 0 := by
    norm_num
    linarith
  have hK : 0 ≤ 5 / 2 * (s + t) - (138 / 100 * s - 4757 / 10000) / 3 := by linarith
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 3927 / 5000 - a by linarith) e0,
    mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ a - 1 / 3 by linarith) e1,
    mul_nonneg (mul_nonneg hK (show 0 ≤ a - 1 / 3 by linarith))
      (show 0 ≤ 3927 / 5000 - a by linarith)]

/-- The property that the bound along the segment lies under a line with small end values. -/
def HasLine (α β : ℂ) (x : ℝ × ℝ) : Prop :=
  ∃ m : ℝ, m ≤ 1 / 100 ∧ realRate x + m < 49 / 50 ∧ ∀ τ ∈ Icc (0 : ℝ) 1,
    shiftedBound 5 0 x (τ • (α.im, β.im)) ≤ realRate x + τ * m

/-- The line with the first coordinate below `0`. -/
theorem hasLine_left (hb : HasBounds α β) (hx : x ∈ box (1 / 25)) (h : 193 / 200 ≤ realRate x)
    (hout : x.1 < 0) : HasLine α β x := by
  obtain ⟨⟨s0, s1⟩, ⟨t0, t1⟩, -⟩ := hb
  have hπ := Real.pi_gt_d4
  obtain ⟨-, hm, he⟩ := neg_coordinate hx h hout
  have hc : π + 5 / 6 ≤ π + 5 * (x.2 - x.1) / 2 := by linarith [hm.1]
  have hσ := mul_le_mul_of_nonneg_right hc (show 0 ≤ β.im - α.im by linarith)
  have h2 : (π - 2 * x.2) * β.im ≤ (π - 2 / 3) * β.im :=
    mul_le_mul_of_nonneg_right (by linarith [hm.1]) (by linarith)
  refine ⟨(π + 69 / 100) * -α.im + (π - 2 * x.2) * β.im -
    (π + 5 * (x.2 - x.1) / 2) * (β.im - α.im), by linarith, ?_, fun τ hτ => ?_⟩
  · have := envelope_le hx.2.1 hx.2.2
    rw [realRate]
    linarith
  · have e1 := envelope_le_add hx.1 (τ * α.im)
    have e2 := envelope_le_add_mul (x := x.2) (by linarith [hm.1]) (by linarith [hm.2])
      (τ * β.im)
    rw [abs_mul, abs_of_nonneg hτ.1, abs_of_neg (by linarith : α.im < 0)] at e1
    rw [max_eq_left (by linarith [hm.2]), abs_mul, abs_of_nonneg hτ.1,
      abs_of_pos (by linarith : 0 < β.im)] at e2
    rw [shiftedBound_smul, realRate]
    linarith

/-- The line with the first coordinate beyond `π/2`. -/
theorem hasLine_right (hb : HasBounds α β) (hx : x ∈ box (1 / 25)) (h : 193 / 200 ≤ realRate x)
    (hout : π / 2 < x.1) : HasLine α β x := by
  obtain ⟨⟨s0, s1⟩, ⟨t0, t1⟩, -⟩ := hb
  have hπ := Real.pi_gt_d4
  have hπ' := Real.pi_lt_d4
  obtain ⟨hm, he, hR⟩ := large_coordinate hx h hout
  have hc : 0 ≤ π + 5 * (x.2 - x.1) / 2 := by linarith
  have hc' := mul_le_mul_of_nonneg_left (show 68 / 100 ≤ β.im - α.im by linarith) hc
  have hk : 1 / x.2 - x.2 / 3 ≤ 3 := by
    have : 1 / x.2 ≤ 3 := by
      rw [div_le_iff₀ (by linarith [hm.1])]
      linarith [hm.1]
    linarith [hm.1]
  have hq : (1 / x.2 - x.2 / 3) * β.im ^ 2 ≤ 5 / 1000 := by
    refine (mul_le_mul_of_nonneg_right hk (sq_nonneg _)).trans ?_
    linarith [pow_le_pow_left₀ (by linarith : 0 ≤ β.im) t1 2]
  refine ⟨(1 / x.2 - x.2 / 3) * β.im ^ 2 - (π + 5 * (x.2 - x.1) / 2) * (β.im - α.im),
    by linarith, by linarith, fun τ hτ => ?_⟩
  have e1 := envelope_le_add_mul (x := x.1) (by linarith) (by linarith [hx.1.2]) (τ * α.im)
  rw [max_eq_right (by linarith), zero_mul, add_zero] at e1
  have e2 := envelope_mul_le hm β.im hτ
  rw [shiftedBound_smul, realRate]
  linarith

/-- The line with the second coordinate below `0`. -/
theorem hasLine_below (hb : HasBounds α β) (hx : x ∈ box (1 / 25)) (h : 193 / 200 ≤ realRate x)
    (hout : x.2 < 0) : HasLine α β x := by
  obtain ⟨⟨s0, s1⟩, ⟨t0, t1⟩, -⟩ := hb
  have hπ := Real.pi_gt_d4
  have hπ' := Real.pi_lt_d4
  obtain ⟨he8, hm, he⟩ := neg_coordinate (swap_mem_box hx) (by rwa [realRate_swap]) hout
  simp only at he8 hm he
  have ha : x.1 ∈ Icc (1 / 3) (3927 / 5000) := ⟨hm.1, by linarith [hm.2]⟩
  have ha0 : 0 < x.1 := by linarith [hm.1]
  have key := below_slope_le (s := -α.im) ha ⟨by linarith, by linarith⟩ ⟨t0, t1⟩
  have hs2 : α.im ^ 2 ≤ 138 / 100 * -α.im - 4757 / 10000 := by
    linarith [mul_nonneg (show 0 ≤ -α.im - 67 / 100 by linarith)
      (show 0 ≤ 71 / 100 + α.im by linarith)]
  have hk : 0 ≤ 1 - x.1 ^ 2 / 3 := by
    linarith [pow_le_one₀ (n := 2) ha0.le (show x.1 ≤ 1 by linarith [ha.2])]
  have h1 := mul_le_mul_of_nonneg_left hs2 hk
  have h2 := mul_le_mul_of_nonneg_left (show 31415 / 10000 ≤ π by linarith)
    (mul_nonneg ha0.le (show 0 ≤ -α.im by linarith))
  have hdiv : (1 / x.1 - x.1 / 3) * α.im ^ 2 + (π + 69 / 100) * β.im -
      (π - 5 * x.1 / 2 - 5 / 160) * (β.im - α.im) + 5 / 100 ≤ 0 := by
    refine nonpos_of_mul_nonpos_right (?_ : x.1 * _ ≤ 0) ha0
    have e : x.1 * ((1 / x.1 - x.1 / 3) * α.im ^ 2) = (1 - x.1 ^ 2 / 3) * α.im ^ 2 := by
      field_simp
    linear_combination e + key + h1 + h2
  have hσ := mul_le_mul_of_nonneg_right
    (show π - 5 * x.1 / 2 - 5 / 160 ≤ π + 5 * (x.2 - x.1) / 2 by linarith)
    (show 0 ≤ β.im - α.im by linarith)
  refine ⟨(1 / x.1 - x.1 / 3) * α.im ^ 2 + (π + 69 / 100) * β.im -
    (π + 5 * (x.2 - x.1) / 2) * (β.im - α.im), by linarith, ?_, fun τ hτ => ?_⟩
  · have := envelope_le hx.1.1 hx.1.2
    rw [realRate]
    linarith
  · have e1 := envelope_mul_le hm α.im hτ
    have e2 := envelope_le_add hx.2 (τ * β.im)
    rw [abs_mul, abs_of_nonneg hτ.1, abs_of_pos (by linarith : 0 < β.im)] at e2
    rw [shiftedBound_smul, realRate]
    linarith

/-- The line with the second coordinate beyond `π/2`. -/
theorem hasLine_above (hb : HasBounds α β) (hx : x ∈ box (1 / 25)) (h : 193 / 200 ≤ realRate x)
    (hout : π / 2 < x.2) : HasLine α β x := by
  obtain ⟨⟨s0, s1⟩, ⟨t0, t1⟩, -⟩ := hb
  have hπ := Real.pi_gt_d4
  obtain ⟨hm, -, -⟩ := large_coordinate (swap_mem_box hx) (by rwa [realRate_swap]) hout
  simp only at hm
  have hσ := mul_le_mul_of_nonneg_right
    (show π + 5 * (π / 4) / 2 ≤ π + 5 * (x.2 - x.1) / 2 by linarith [hm.2])
    (show 0 ≤ β.im - α.im by linarith)
  have h1 : (π - 2 * x.1) * -α.im ≤ π * -α.im :=
    mul_le_mul_of_nonneg_right (by linarith [hm.1]) (by linarith)
  have h2 := mul_nonneg (show 0 ≤ π by linarith) (show 0 ≤ β.im by linarith)
  have h3 := mul_le_mul_of_nonneg_left (show 68 / 100 ≤ β.im - α.im by linarith)
    (show 0 ≤ π by linarith)
  refine ⟨(π - 2 * x.1) * -α.im - (π + 5 * (x.2 - x.1) / 2) * (β.im - α.im), by linarith, ?_,
    fun τ hτ => ?_⟩
  · have := envelope_le hx.1.1 hx.1.2
    have := envelope_zero_nonpos hout.le (by linarith [hx.2.2])
    rw [realRate]
    linarith
  · have e1 := envelope_le_add_mul (x := x.1) (by linarith [hm.1]) (by linarith [hm.2]) (τ * α.im)
    have e2 := envelope_le_add_mul (x := x.2) (by linarith) (by linarith [hx.2.2]) (τ * β.im)
    rw [max_eq_left (by linarith [hm.2]), abs_mul, abs_of_nonneg hτ.1,
      abs_of_neg (by linarith : α.im < 0)] at e1
    rw [max_eq_right (by linarith), zero_mul, add_zero] at e2
    rw [shiftedBound_smul, realRate]
    linarith

/-- Outside the square the bound along the segment of the shift lies under a line whose values
at both ends are small. -/
theorem exists_line (hb : HasBounds α β) (hx : x ∈ box (1 / 25)) (h : 193 / 200 ≤ realRate x)
    (hout : ¬(x.1 ∈ Icc 0 (π / 2) ∧ x.2 ∈ Icc 0 (π / 2))) : HasLine α β x := by
  rcases not_and_or.1 hout with h' | h' <;> rcases not_and_or.1 h' with h'' | h'' <;>
    rw [not_le] at h''
  · exact hasLine_left hb hx h h''
  · exact hasLine_right hb hx h h''
  · exact hasLine_below hb hx h h''
  · exact hasLine_above hb hx h h''

/-- **The shift through the saddle.** -/
theorem isShiftable_main (hs : IsSaddle 5 α β) (hb : HasBounds α β)
    (hsaddle : 193 / 200 < realRate (α.re, β.re)) :
    IsShiftable 5 (1 / 25) (193 / 200) (potential 5 α β).re 0 (α.im, β.im) {(α.re, β.re)} := by
  have hπ := Real.pi_gt_three
  have hV := hb.2.2
  have htop : ∀ x ∈ box (1 / 25), 193 / 200 ≤ realRate x → x ∉ ({(α.re, β.re)} : Set (ℝ × ℝ)) →
      shiftedBound 5 0 x (α.im, β.im) < (potential 5 α β).re := fun x hx h hX => by
    by_cases hsq : x.1 ∈ Icc 0 (π / 2) ∧ x.2 ∈ Icc 0 (π / 2)
    · exact shiftedBound_lt_of_square hs hsq.1 hsq.2 hX
    · obtain ⟨m, -, hm, hline⟩ := exists_line hb hx h hsq
      have := hline 1 (by simp)
      rw [one_smul, one_mul] at this
      linarith
  refine ⟨fun x hx hxθ y _ => ?_, fun x hx h y hy => ?_, fun x hx hxθ τ hτ => ?_, htop⟩
  · obtain ⟨h1, h2⟩ := shiftedBound_axes_le hx hxθ.ge y
    have := mul_nonneg (show 0 ≤ π - 69 / 100 by linarith) (abs_nonneg y)
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨h1, h2⟩ := shiftedBound_axes_le hx h y
    rw [hy, mul_one] at h1 h2
    have := envelope_le hx.1.1 hx.1.2
    have := envelope_le hx.2.1 hx.2.2
    simp only [realRate] at h1 h2
    exact ⟨by rw [hy, mul_one]; linarith, by rw [hy, mul_one]; linarith⟩
  by_cases hsq : x.1 ∈ Icc 0 (π / 2) ∧ x.2 ∈ Icc 0 (π / 2)
  · have hne : x ≠ (α.re, β.re) := fun e => by rw [e] at hxθ; linarith
    have ht := shiftedBound_lt_of_square hs hsq.1 hsq.2 hne
    have hc := (convexOn_potentialBound 5 hsq.1 hsq.2).2 (mem_univ (0 : ℝ × ℝ))
      (mem_univ (α.im, β.im)) (sub_nonneg.2 hτ.2) hτ.1 (by ring)
    simp only [smul_zero, zero_add] at hc
    have e0 : potentialBound 5 x.1 x.2 (0 : ℝ × ℝ).1 (0 : ℝ × ℝ).2 = 193 / 200 := by
      simp [potentialBound, ← hxθ, realRate]
    simp only [e0, smul_eq_mul] at hc
    simp only [shiftedBound, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero] at ht ⊢
    rcases hτ.2.eq_or_lt with rfl | hτ1
    · simpa using ht
    · nlinarith [mul_lt_mul_of_pos_left (show (193 / 200 : ℝ) < (potential 5 α β).re by linarith)
        (sub_pos.2 hτ1), mul_le_mul_of_nonneg_left ht.le hτ.1]
  · obtain ⟨m, hm, -, hline⟩ := exists_line hb hx hxθ.ge hsq
    have := hline τ hτ
    rw [hxθ] at this
    nlinarith [mul_le_mul_of_nonneg_left hm hτ.1, hτ.2]

end Five

end WRT.FigureEightAsymptotics

end
