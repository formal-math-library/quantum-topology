import Canon.Lemmas.Hyperbolic.Lobachevsky.Concavity
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Dominance.Defs
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Potential
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Saddle

/-!
# Dominance of the saddle for slopes at least six

For `p ≥ 6` the threshold is the largest value of the real rate on the line
`β - α = -2 π / p` of the square.  It exceeds `2 Λ (π / 6)`, so the set where the real rate is at
least the threshold lies inside the open square, and by concavity it lies in the strip
`|p (β - α)| ≤ 2 π`.  There the linear phase has a rate in `[0, 2 π]`, which the decay `4 π` of
the kernel dominates.

## Main results

* `WRT.FigureEightAsymptotics.exists_dominance_of_six_le`.
-/

noncomputable section

open Complex Set
open scoped Real

namespace WRT.FigureEightAsymptotics

open Hyperbolic (lobachevsky)

/-- The sum of the values at `π/12` and `5π/12` is four thirds of the value at `π/4`. -/
theorem lobachevsky_add_pi_div_twelve :
    lobachevsky (π / 12) + lobachevsky (5 * π / 12) = 4 / 3 * lobachevsky (π / 4) := by
  have h := Hyperbolic.lobachevsky_nat_mul 3 (π / 12)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_ofNat, Nat.cast_zero,
    Nat.cast_one, zero_add, zero_mul, zero_div, add_zero, one_mul] at h
  rw [show π / 12 + π / 3 = 5 * π / 12 by ring,
    show π / 12 + 2 * π / 3 = π - π / 4 by ring, Hyperbolic.lobachevsky_pi_sub,
    show (3 : ℝ) * (π / 12) = π / 4 by ring] at h
  linarith

/-- The threshold: the largest real rate on the line `β - α = -2 π / p`. -/
theorem exists_threshold {p : ℝ} (hp : 6 ≤ p) :
    ∃ θ : ℝ, 2 * lobachevsky (π / 6) < θ ∧
      p * (4 * lobachevsky (π / 6) - θ) < 4 * π ∧
      (∃ a ∈ Ioo 0 (π / 2), ∃ b ∈ Ioo 0 (π / 2), p * (b - a) = -(2 * π) ∧
        θ = 2 * lobachevsky a + 2 * lobachevsky b) ∧
      ∀ a ∈ Icc 0 (π / 2), ∀ b ∈ Icc 0 (π / 2),
        θ ≤ 2 * lobachevsky a + 2 * lobachevsky b → |p * (b - a)| ≤ 2 * π := by
  have hpi := Real.pi_pos
  have hp0 : 0 < p := by linarith
  have hlt : 2 * π / p ≤ π / 2 := by rw [div_le_iff₀ hp0]; nlinarith
  have hpos : 0 < 2 * π / p := by positivity
  obtain ⟨a, ha, hmax⟩ := (isCompact_Icc (a := 2 * π / p) (b := π / 2)).exists_isMaxOn
    (nonempty_Icc.2 hlt) (f := fun a => 2 * lobachevsky a + 2 * lobachevsky (a - 2 * π / p))
    (((Hyperbolic.lobachevsky_continuous.const_mul 2).add
      ((Hyperbolic.lobachevsky_continuous.comp (by fun_prop)).const_mul 2)).continuousOn)
  set θ := 2 * lobachevsky a + 2 * lobachevsky (a - 2 * π / p) with hθ
  have hle : ∀ c ∈ Icc (2 * π / p) (π / 2),
      2 * lobachevsky c + 2 * lobachevsky (c - 2 * π / p) ≤ θ := fun c hc => hmax hc
  -- the test point on the segment from `(π/6, π/6)` to `(5π/12, π/12)`
  set w := 6 / p with hw
  have hw0 : 0 < w := by positivity
  have hw1 : w ≤ 1 := (div_le_one hp0).2 hp
  have hI : ∀ c : ℝ, 0 ≤ c → c ≤ π / 2 → c ∈ Icc (0 : ℝ) (π / 2) := fun c h1 h2 => ⟨h1, h2⟩
  have hca := (strictConcaveOn_height 0).concaveOn.2 (hI (π / 6) (by positivity) (by linarith))
    (hI (5 * π / 12) (by positivity) (by linarith)) (sub_nonneg.2 hw1) hw0.le (by ring)
  have hcb := (strictConcaveOn_height 0).concaveOn.2 (hI (π / 6) (by positivity) (by linarith))
    (hI (π / 12) (by positivity) (by linarith)) (sub_nonneg.2 hw1) hw0.le (by ring)
  simp only [smul_eq_mul, height_zero_right] at hca hcb
  have hwπ : 2 * π / p = w * (π / 3) := by rw [hw]; field_simp; ring
  have htest := hle ((1 - w) * (π / 6) + w * (5 * π / 12))
    ⟨by rw [hwπ]; nlinarith, by nlinarith⟩
  rw [show (1 - w) * (π / 6) + w * (5 * π / 12) - 2 * π / p =
    (1 - w) * (π / 6) + w * (π / 12) by rw [hwπ]; ring] at htest
  have h12 := lobachevsky_add_pi_div_twelve
  have h4 := Hyperbolic.lt_lobachevsky_pi_div_four
  have h6 := Hyperbolic.lobachevsky_pi_div_six_lt
  have h46 := Hyperbolic.lobachevsky_le_pi_div_six (show 0 ≤ π / 4 by positivity) (by linarith)
  have hw6 : w * p = 6 := by rw [hw]; field_simp
  have hbig : (1 - w) * (4 * lobachevsky (π / 6)) + w * 1.146 ≤ θ := by
    have : w * (1.146 / 2) ≤ w * (lobachevsky (π / 12) + lobachevsky (5 * π / 12)) :=
      mul_le_mul_of_nonneg_left (by linarith) hw0.le
    linarith
  have hθ6 : 2 * lobachevsky (π / 6) < θ := by nlinarith
  -- the maximum is attained inside
  have hmem : a ∈ Ioo (2 * π / p) (π / 2) := by
    refine ⟨lt_of_le_of_ne ha.1 fun he => ?_, lt_of_le_of_ne ha.2 fun he => ?_⟩
    · rw [hθ, ← he, sub_self, Hyperbolic.lobachevsky_zero] at hθ6
      linarith [Hyperbolic.lobachevsky_le_pi_div_six hpos.le hlt]
    · rw [hθ, he, Hyperbolic.lobachevsky_pi_div_two] at hθ6
      linarith [Hyperbolic.lobachevsky_le_pi_div_six
        (show 0 ≤ π / 2 - 2 * π / p by linarith) (by linarith)]
  refine ⟨θ, hθ6, ?_, ⟨a, ⟨by linarith [hmem.1], hmem.2⟩, a - 2 * π / p,
    ⟨by linarith [hmem.1], by linarith [hmem.2]⟩, by field_simp; ring, hθ⟩, ?_⟩
  · have h1 : p * (4 * lobachevsky (π / 6) - θ) ≤
        p * (w * (4 * lobachevsky (π / 6) - 1.146)) :=
      mul_le_mul_of_nonneg_left (by linarith) hp0.le
    rw [← mul_assoc, mul_comm p w, hw6] at h1
    linarith [Real.pi_gt_three]
  intro c hc d hd hcd
  by_contra hfar
  rw [not_le] at hfar
  have hne : p * (d - c) ≠ 0 := fun h0 => by rw [h0, abs_zero] at hfar; linarith
  have hne' : c ≠ d := fun h0 => hne (by rw [h0, sub_self, mul_zero])
  set s := 2 * π / (p * (d - c)) with hs
  have hs1 : |s| < 1 := by
    rw [hs, abs_div, abs_of_pos Real.two_pi_pos, div_lt_one (abs_pos.2 hne)]
    exact hfar
  obtain ⟨hs2, hs3⟩ := abs_lt.1 hs1
  have ht0 : 0 < (1 + s) / 2 := by linarith
  have ht1 : 0 < 1 - (1 + s) / 2 := by linarith
  have hA := (strictConcaveOn_height 0).2 hc hd hne' ht1 ht0 (by ring)
  have hB := (strictConcaveOn_height 0).2 hd hc hne'.symm ht1 ht0 (by ring)
  simp only [smul_eq_mul, height_zero_right] at hA hB
  have hdiff : (1 - (1 + s) / 2) * c + (1 + s) / 2 * d - 2 * π / p =
      (1 - (1 + s) / 2) * d + (1 + s) / 2 * c := by
    have hsd : s * (d - c) = 2 * π / p := by
      rw [hs]; field_simp [sub_ne_zero.2 hne'.symm]
    linear_combination hsd
  have hA' := (strictConcaveOn_height 0).1 hc hd ht1.le ht0.le (by ring)
  have hB' := (strictConcaveOn_height 0).1 hd hc ht1.le ht0.le (by ring)
  simp only [smul_eq_mul] at hA' hB'
  have h := hle ((1 - (1 + s) / 2) * c + (1 + s) / 2 * d)
    ⟨by linarith [hB'.1], hA'.2⟩
  rw [hdiff] at h
  linarith

/-- The real rate of one coordinate on the collar. -/
theorem envelope_zero_le {x : ℝ} (hx : -(1 / 2) ≤ x) :
    envelope x 0 ≤ 2 * lobachevsky |x| := by
  rw [envelope, height_zero_right, Real.sinh_zero]
  rcases le_total 0 x with h | h
  · rw [max_eq_right (by linarith)]; simp
  · rw [max_eq_left (by linarith), zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs,
      abs_of_nonpos h]
    have := Real.log_nonpos (by linarith : (0 : ℝ) ≤ 2 * -x) (by linarith)
    nlinarith

/-- The real rate over the closed square. -/
theorem realRate_eq {x : ℝ × ℝ} (h1 : 0 ≤ x.1) (h2 : 0 ≤ x.2) :
    realRate x = 2 * lobachevsky x.1 + 2 * lobachevsky x.2 := by
  rw [realRate, envelope_of_nonneg h1, envelope_of_nonneg h2, height_zero_right, height_zero_right]

/-- The set over a narrow collar where the real rate is at least a threshold above `2 Λ (π/6)`
lies in the open square, away from the lines `α = 0` and `β = 0`. -/
theorem exists_collar {θ : ℝ} (hθ : 2 * lobachevsky (π / 6) < θ) :
    ∃ ρ ∈ Ioo 0 (π / 8), 4 * lobachevsky ρ < θ ∧
      ∀ x ∈ box ρ, θ ≤ realRate x → x ∈ Ioo ρ (π / 2) ×ˢ Ioo ρ (π / 2) := by
  have hpi := Real.pi_pos
  obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.1
    (Hyperbolic.lobachevsky_continuous.continuousAt (x := (0 : ℝ)))
    ((θ - 2 * lobachevsky (π / 6)) / 4) (by linarith)
  set ρ := min (η / 2) (π / 16) with hρ
  have hρ0 : 0 < ρ := lt_min (by linarith) (by positivity)
  have hρ1 : ρ ≤ π / 16 := min_le_right _ _
  have hρ2 : ρ < η := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hsmall : ∀ t, |t| ≤ ρ → lobachevsky t < (θ - 2 * lobachevsky (π / 6)) / 4 := by
    intro t ht
    have := hball (show dist t 0 < η by rw [Real.dist_eq, sub_zero]; linarith)
    rw [Hyperbolic.lobachevsky_zero, Real.dist_eq, sub_zero] at this
    exact lt_of_le_of_lt (le_abs_self _) this
  have h6 := Hyperbolic.lobachevsky_nonneg (show 0 ≤ π / 6 by positivity) (by linarith)
  have hπ4 := Real.pi_lt_four
  have hneg : ∀ t ∈ Icc (π / 2) (π / 2 + ρ), lobachevsky t ≤ 0 := by
    intro t ht
    have := Hyperbolic.lobachevsky_nonneg (show 0 ≤ π - t by linarith [ht.2]) (by linarith [ht.1])
    rw [Hyperbolic.lobachevsky_pi_sub] at this
    linarith
  have hup : ∀ t ∈ Icc (-ρ) (π / 2 + ρ), envelope t 0 ≤ 2 * lobachevsky (π / 6) := by
    intro t ht
    refine (envelope_zero_le (by linarith [ht.1])).trans ?_
    rcases le_total |t| (π / 2) with h | h
    · linarith [Hyperbolic.lobachevsky_le_pi_div_six (abs_nonneg t) h]
    · have h1 : |t| ≤ π / 2 + ρ := abs_le.2 ⟨by linarith [ht.1], ht.2⟩
      linarith [hneg |t| ⟨h, h1⟩]
  have hout : ∀ t ∈ Icc (-ρ) (π / 2 + ρ), t ∉ Ioo ρ (π / 2) →
      envelope t 0 < θ - 2 * lobachevsky (π / 6) := by
    intro t ht hn
    refine (envelope_zero_le (by linarith [ht.1])).trans_lt ?_
    rcases le_or_gt t ρ with h | h
    · linarith [hsmall |t| (by rw [abs_abs]; exact abs_le.2 ⟨ht.1, h⟩)]
    · have h2 : π / 2 ≤ t := by
        by_contra h3
        exact hn ⟨h, not_le.1 h3⟩
      rw [abs_of_pos (hρ0.trans h)]
      linarith [hneg t ⟨h2, ht.2⟩]
  refine ⟨ρ, ⟨hρ0, by linarith⟩, ?_, fun x hx hθx => ⟨?_, ?_⟩⟩
  · linarith [hsmall ρ (le_of_eq (abs_of_pos hρ0))]
  · by_contra hn
    rw [realRate] at hθx
    linarith [hout x.1 hx.1 hn, hup x.2 hx.2]
  · by_contra hn
    rw [realRate] at hθx
    linarith [hout x.2 hx.2 hn, hup x.1 hx.1]

/-- The two coordinate segments, from a bound of the slopes. -/
theorem shiftedBound_axis_lt {p : ℤ} {κ x : ℝ × ℝ} {ς : ℝ}
    (h1 : x.1 ∈ Ioo 0 (π / 2)) (h2 : x.2 ∈ Ioo 0 (π / 2)) {y : ℝ}
    (hκ1 : realRate x + (|π + p * (x.2 - x.1) / 2 + κ.1| - 2 * x.1 - 3 * π) * |y| < ς)
    (hκ2 : realRate x + (|κ.2 - (π + p * (x.2 - x.1) / 2)| - 2 * x.2 - 3 * π) * |y| < ς) :
    shiftedBound p κ x (y, 0) - 4 * π * |y| < ς ∧
      shiftedBound p κ x (0, y) - 4 * π * |y| < ς := by
  have e1 := (abs_le.1 (abs_height_sub_le ⟨h1.1.le, h1.2.le⟩ y 0)).2
  have e2 := (abs_le.1 (abs_height_sub_le ⟨h2.1.le, h2.2.le⟩ y 0)).2
  rw [sub_zero] at e1 e2
  have n1 := (le_abs_self _).trans_eq (abs_mul (π + p * (x.2 - x.1) / 2 + κ.1) y)
  have n2 := (le_abs_self _).trans_eq (abs_mul (κ.2 - (π + p * (x.2 - x.1) / 2)) y)
  simp only [realRate, envelope_of_nonneg h1.1.le, envelope_of_nonneg h2.1.le] at hκ1 hκ2
  simp only [shiftedBound, potentialBound, envelope_of_nonneg h1.1.le, envelope_of_nonneg h2.1.le]
  constructor <;> nlinarith

/-- At the saddle the rate is at most the real rate below it. -/
theorem IsSaddle.re_potential_le_realRate {p : ℤ} {α β : ℂ} (h : IsSaddle p α β) :
    (potential p α β).re ≤ realRate (α.re, β.re) := by
  have key : ∀ z : ℂ, z.re ∈ Ioo 0 (π / 2) →
      height z.re z.im + (lobDeriv z).im * z.im ≤ height z.re 0 := by
    intro z hz
    have h1 : z.re < π := by linarith [hz.2, Real.pi_pos]
    have hd : HasDerivAt (height z.re) (-(lobDeriv z).im) z.im := by
      have hd := hasDerivAt_height_snd hz.1 h1 z.im
      rw [re_add_im] at hd
      refine hd.congr_deriv ?_
      rw [WRT.FigureEightAsymptotics.im_lobDeriv hz.1 h1]
      ring
    rcases lt_trichotomy z.im 0 with hlt | heq | hgt
    · have := (convexOn_height (Ioo_subset_Icc_self hz)).le_slope_of_hasDerivAt
        (mem_univ _) (mem_univ _) hlt hd
      rw [slope_def_field, le_div_iff₀ (by linarith)] at this
      linarith
    · rw [heq]; simp
    · have := (convexOn_height (Ioo_subset_Icc_self hz)).slope_le_of_hasDerivAt
        (mem_univ _) (mem_univ _) hgt hd
      rw [slope_def_field, div_le_iff₀ (by linarith)] at this
      linarith
  obtain ⟨hl, hr⟩ := h.im_lobDeriv
  have ka := key α h.re_mem_left
  have kb := key β h.re_mem_right
  rw [hl] at ka
  rw [hr] at kb
  rw [re_potential p h.re_mem_left.1 (by linarith [h.re_mem_left.2, Real.pi_pos])
      h.re_mem_right.1 (by linarith [h.re_mem_right.2, Real.pi_pos]), realRate,
    envelope_of_nonneg h.re_mem_left.1.le, envelope_of_nonneg h.re_mem_right.1.le, potentialBound,
    envelope_of_nonneg h.re_mem_left.1.le, envelope_of_nonneg h.re_mem_right.1.le]
  linarith

/-- The coordinate segments stay below the rate, given bounds of the two slopes at `|y| = 1`. -/
theorem side_and_line {p : ℤ} {ρ θ ς : ℝ} {κ : ℝ × ℝ} (hρ : 0 ≤ ρ) (hθς : θ < ς)
    (hin : ∀ x ∈ box ρ, θ ≤ realRate x → x ∈ Ioo ρ (π / 2) ×ˢ Ioo ρ (π / 2))
    (hκ : ∀ x ∈ box ρ, θ ≤ realRate x →
      realRate x + (|π + p * (x.2 - x.1) / 2 + κ.1| - 2 * x.1 - 3 * π) < θ ∧
        realRate x + (|κ.2 - (π + p * (x.2 - x.1) / 2)| - 2 * x.2 - 3 * π) < θ) :
    (∀ x ∈ box ρ, realRate x = θ → ∀ y : ℝ, |y| ≤ 1 →
      shiftedBound p κ x (y, 0) - 4 * π * |y| < ς ∧
        shiftedBound p κ x (0, y) - 4 * π * |y| < ς) ∧
    (∀ x ∈ box ρ, θ ≤ realRate x → ∀ y : ℝ, |y| = 1 →
      shiftedBound p κ x (y, 0) - 4 * π * |y| < ς ∧
        shiftedBound p κ x (0, y) - 4 * π * |y| < ς) := by
  refine ⟨fun x hx hxθ y _ => ?_, fun x hx hxθ y hy => ?_⟩
  · obtain ⟨h1, h2⟩ := hin x hx hxθ.ge
    obtain ⟨k1, k2⟩ := hκ x hx hxθ.ge
    rw [hxθ] at k1 k2
    refine shiftedBound_axis_lt ⟨hρ.trans_lt h1.1, h1.2⟩ ⟨hρ.trans_lt h2.1, h2.2⟩ ?_ ?_ <;>
      · rw [hxθ]; nlinarith [abs_nonneg y]
  · obtain ⟨h1, h2⟩ := hin x hx hxθ
    obtain ⟨k1, k2⟩ := hκ x hx hxθ
    refine shiftedBound_axis_lt ⟨hρ.trans_lt h1.1, h1.2⟩ ⟨hρ.trans_lt h2.1, h2.2⟩ ?_ ?_ <;>
      · rw [hy, mul_one]; linarith

/-- The shift through the saddle over the square. -/
theorem IsSaddle.isShiftable_main {p : ℤ} {α β : ℂ} {ρ θ : ℝ} (h : IsSaddle p α β)
    (hρ : 0 < ρ) (hθς : θ < (potential p α β).re)
    (hq : 4 * lobachevsky (π / 6) - θ < π / 2)
    (hin : ∀ x ∈ box ρ, θ ≤ realRate x → x ∈ Ioo ρ (π / 2) ×ˢ Ioo ρ (π / 2))
    (hL : ∀ x ∈ box ρ, θ ≤ realRate x → realRate x ≤ 4 * lobachevsky (π / 6) ∧
      0 ≤ π + p * (x.2 - x.1) / 2 ∧ π + p * (x.2 - x.1) / 2 ≤ 2 * π) :
    IsShiftable p ρ θ (potential p α β).re 0 (α.im, β.im) {(α.re, β.re)} := by
  have hpos : ∀ t : ℝ, t ∈ Ioo ρ (π / 2) → t ∈ Ioo 0 (π / 2) := fun t ht =>
    ⟨hρ.trans ht.1, ht.2⟩
  have hmain : ∀ x ∈ box ρ, θ ≤ realRate x → x ∉ ({(α.re, β.re)} : Set (ℝ × ℝ)) →
      shiftedBound p 0 x (α.im, β.im) < (potential p α β).re := by
    intro x hx hθx hX
    obtain ⟨h1, h2⟩ := hin x hx hθx
    have := h.re_potential_lt_of_ne (hpos _ h1) (hpos _ h2) (a := x.1) (b := x.2) hX
    rw [re_potential p (by simpa using (hpos _ h1).1)
      (by simpa using h1.2.trans (by linarith [Real.pi_pos]))
      (by simpa using (hpos _ h2).1)
      (by simpa using h2.2.trans (by linarith [Real.pi_pos]))] at this
    simpa [shiftedBound] using this
  have hsaddle : θ < realRate (α.re, β.re) := hθς.trans_le h.re_potential_le_realRate
  obtain ⟨hside, hline⟩ := side_and_line (p := p) (κ := 0) hρ.le hθς hin (fun x hx hθx => by
    obtain ⟨h1, h2⟩ := hin x hx hθx
    obtain ⟨hle, hc0, hc1⟩ := hL x hx hθx
    simp only [Prod.fst_zero, Prod.snd_zero, add_zero, zero_sub, abs_neg]
    rw [abs_of_nonneg hc0]
    constructor <;> linarith [h1.1, h2.1, Real.pi_pos])
  refine ⟨hside, hline, fun x hx hxθ τ hτ => ?_, hmain⟩
  obtain ⟨h1, h2⟩ := hin x hx hxθ.ge
  have hne : x ∉ ({(α.re, β.re)} : Set (ℝ × ℝ)) := fun e => by
    rw [mem_singleton_iff] at e; rw [e] at hxθ; linarith
  have htop := hmain x hx hxθ.ge hne
  have c1 := (convexOn_height (Ioo_subset_Icc_self (hpos _ h1))).2 (mem_univ (0 : ℝ))
    (mem_univ α.im)
    (sub_nonneg.2 hτ.2) hτ.1 (by ring)
  have c2 := (convexOn_height (Ioo_subset_Icc_self (hpos _ h2))).2 (mem_univ (0 : ℝ))
    (mem_univ β.im)
    (sub_nonneg.2 hτ.2) hτ.1 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add] at c1 c2
  simp only [realRate, envelope_of_nonneg (hpos _ h1).1.le,
    envelope_of_nonneg (hpos _ h2).1.le] at hxθ
  simp only [shiftedBound, potentialBound, envelope_of_nonneg (hpos _ h1).1.le,
    envelope_of_nonneg (hpos _ h2).1.le, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at htop ⊢
  rcases eq_or_lt_of_le hτ.2 with rfl | hτ1
  · linarith
  · have u1 := mul_lt_mul_of_pos_left hθς (sub_pos.2 hτ1)
    have u2 := mul_le_mul_of_nonneg_left htop.le hτ.1
    rw [← hxθ] at u1
    linarith

/-- Along the diagonal against a total rate `2 π σ`, `σ = ±1`, the rate falls linearly. -/
theorem shiftedBound_diagonal_le {p : ℤ} {κ x : ℝ × ℝ} {ρ σ y : ℝ} (hσ : |σ| = 1) (hy : 0 ≤ y)
    (hρ : 0 ≤ ρ) (h1 : x.1 ∈ Ioo ρ (π / 2)) (h2 : x.2 ∈ Ioo ρ (π / 2))
    (hκ : κ.1 + κ.2 = 2 * π * σ) :
    shiftedBound p κ x (-(σ * y), -(σ * y)) ≤ realRate x - 4 * ρ * y := by
  have habs : |-(σ * y)| = y := by rw [abs_neg, abs_mul, hσ, one_mul, abs_of_nonneg hy]
  have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self σ, hσ, one_mul]
  have b1 := (abs_le.1 (abs_height_sub_le ⟨(hρ.trans_lt h1.1).le, h1.2.le⟩ (-(σ * y)) 0)).2
  have b2 := (abs_le.1 (abs_height_sub_le ⟨(hρ.trans_lt h2.1).le, h2.2.le⟩ (-(σ * y)) 0)).2
  rw [sub_zero, habs] at b1 b2
  have hlin : κ.1 * -(σ * y) + κ.2 * -(σ * y) = -(2 * π * y) := by
    linear_combination (-(σ * y)) * hκ - 2 * π * y * hσ2
  simp only [shiftedBound, potentialBound, realRate, envelope_of_nonneg (hρ.trans h1.1.le),
    envelope_of_nonneg (hρ.trans h2.1.le), sub_self, mul_zero, sub_zero]
  linarith [mul_le_mul_of_nonneg_right h1.1.le hy, mul_le_mul_of_nonneg_right h2.1.le hy]

/-- Rates `κ` in quarter turns in the windows `[-6, 2)` and `[-2, 6)` whose sum is `±4` turns:
a shift along the diagonal leaves everything below the threshold. -/
theorem exists_isShiftable_quarter {p : ℤ} {ρ θ ς : ℝ} {m n : ℤ} (hp : 6 ≤ p) (hρ : 0 < ρ)
    (hm : -6 ≤ m ∧ m ≤ 1) (hn : -2 ≤ n ∧ n ≤ 5) (hmn : m + n = 4 ∨ m + n = -4)
    (hθ : 0 < θ) (hθς : θ < ς) (hq : 4 * lobachevsky (π / 6) - θ < π / 2)
    (hslack : p * (4 * lobachevsky (π / 6) - θ) < 4 * π)
    (hin : ∀ x ∈ box ρ, θ ≤ realRate x → x ∈ Ioo ρ (π / 2) ×ˢ Ioo ρ (π / 2))
    (hL : ∀ x ∈ box ρ, θ ≤ realRate x → realRate x ≤ 4 * lobachevsky (π / 6) ∧
      0 ≤ π + p * (x.2 - x.1) / 2 ∧ π + p * (x.2 - x.1) / 2 ≤ 2 * π) :
    ∃ v, IsShiftable p ρ θ ς (π / 2 * m, π / 2 * n) v ∅ := by
  have hpi := Real.pi_pos
  have hp' : (6 : ℝ) ≤ p := by exact_mod_cast hp
  have hm' : (-6 : ℝ) ≤ m ∧ (m : ℝ) ≤ 1 := ⟨by exact_mod_cast hm.1, by exact_mod_cast hm.2⟩
  have hn' : (-2 : ℝ) ≤ n ∧ (n : ℝ) ≤ 5 := ⟨by exact_mod_cast hn.1, by exact_mod_cast hn.2⟩
  set L := lobachevsky (π / 6) / ρ with hLdef
  have hL0 : 0 ≤ L :=
    div_nonneg (Hyperbolic.lobachevsky_nonneg (by positivity) (by linarith)) hρ.le
  have hρL : ρ * L = lobachevsky (π / 6) := by rw [hLdef]; field_simp [hρ.ne']
  -- the shift is against the sign of the sum of the two rates
  obtain ⟨σ, hσ, hκ⟩ : ∃ σ : ℝ, |σ| = 1 ∧ π / 2 * (m : ℝ) + π / 2 * n = 2 * π * σ := by
    rcases hmn with e | e <;> rw [← mul_add, ← Int.cast_add, e]
    · exact ⟨1, abs_one, by push_cast; ring⟩
    · exact ⟨-1, by simp, by push_cast; ring⟩
  obtain ⟨hside, hline⟩ := side_and_line (p := p) (κ := (π / 2 * (m : ℝ), π / 2 * (n : ℝ)))
    hρ.le hθς hin (fun x hx hθx => by
      obtain ⟨h1, h2⟩ := hin x hx hθx
      obtain ⟨hle, hc0, hc1⟩ := hL x hx hθx
      have hdef : p * (x.2 - x.1) = 2 * (π + p * (x.2 - x.1) / 2) - 2 * π := by ring
      -- either a quarter turn is left over, or the distance to the line is
      have hs : p * (realRate x - θ) < 4 * π :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) hslack
      have h1' : 0 ≤ (p : ℝ) * x.1 := mul_nonneg (by linarith) (by linarith [h1.1])
      have h2' : 0 ≤ (p : ℝ) * x.2 := mul_nonneg (by linarith) (by linarith [h2.1])
      have k1 : 4 * π ≤ p * (2 * x.1 + (π + p * (x.2 - x.1) / 2)) := by
        linarith [mul_nonneg (sub_nonneg.2 (show (4 : ℝ) ≤ p by linarith)) hc0]
      have k2 : 4 * π ≤ p * (2 * x.2 + (2 * π - (π + p * (x.2 - x.1) / 2))) := by
        linarith [mul_nonneg (sub_nonneg.2 (show (4 : ℝ) ≤ p by linarith)) (sub_nonneg.2 hc1)]
      have k1' := lt_of_mul_lt_mul_left (hs.trans_le k1) (by linarith)
      have k2' := lt_of_mul_lt_mul_left (hs.trans_le k2) (by linarith)
      have m1 : π / 2 * (m : ℝ) ≤ π / 2 * 1 := mul_le_mul_of_nonneg_left hm'.2 (by linarith)
      have m2 : π / 2 * -6 ≤ π / 2 * (m : ℝ) := mul_le_mul_of_nonneg_left hm'.1 (by linarith)
      have n1 : π / 2 * (n : ℝ) ≤ π / 2 * 5 := mul_le_mul_of_nonneg_left hn'.2 (by linarith)
      have n2 : π / 2 * -2 ≤ π / 2 * (n : ℝ) := mul_le_mul_of_nonneg_left hn'.1 (by linarith)
      constructor
      · rcases abs_choice (π + p * (x.2 - x.1) / 2 + π / 2 * m) with e | e <;> simp only [e] <;>
          linarith [h1.1]
      · rcases abs_choice (π / 2 * n - (π + p * (x.2 - x.1) / 2)) with e | e <;> simp only [e] <;>
          linarith [h2.1])
  have hdrop : ∀ x ∈ box ρ, θ ≤ realRate x → ∀ τ : ℝ, 0 ≤ τ →
      shiftedBound p (π / 2 * m, π / 2 * n) x (τ • (-(σ * L), -(σ * L))) ≤
        realRate x - 4 * (τ * lobachevsky (π / 6)) := by
    intro x hx hθx τ hτ
    obtain ⟨h1, h2⟩ := hin x hx hθx
    have e : τ • (-(σ * L), -(σ * L)) = (-(σ * (τ * L)), -(σ * (τ * L))) := by
      simp [mul_left_comm]
    rw [e, ← hρL, show 4 * (τ * (ρ * L)) = 4 * ρ * (τ * L) by ring]
    exact shiftedBound_diagonal_le hσ (mul_nonneg hτ hL0) hρ.le h1 h2 hκ
  refine ⟨(-(σ * L), -(σ * L)), hside, hline, fun x hx hxθ τ hτ => ?_, fun x hx hθx _ => ?_⟩
  · have := hdrop x hx hxθ.ge τ hτ.1
    linarith [mul_nonneg hτ.1 (Hyperbolic.lobachevsky_nonneg
      (show 0 ≤ π / 6 by positivity) (by linarith))]
  · have := hdrop x hx hθx 1 zero_le_one
    rw [one_smul] at this
    linarith [(hL x hx hθx).1]

/-- **Dominance for slopes at least six.** -/
theorem exists_dominance_of_six_le {p : ℤ} {α β : ℂ} (hp : 6 ≤ p) (h : IsSaddle p α β) :
    ∃ ρ θ, Dominance p α β ρ θ := by
  have hpi := Real.pi_pos
  have hp' : (6 : ℝ) ≤ p := by exact_mod_cast hp
  obtain ⟨θ, hθ, hslack, ⟨a, ha, b, hb, hab, hθab⟩, hstrip⟩ := exists_threshold hp'
  obtain ⟨ρ, hρ, hcorner, hin⟩ := exists_collar hθ
  have hL6 := Hyperbolic.lobachevsky_pi_div_six_lt
  have h60 := Hyperbolic.lobachevsky_nonneg (show 0 ≤ π / 6 by positivity) (by linarith)
  have hq : 4 * lobachevsky (π / 6) - θ < π / 2 := by linarith [Real.pi_gt_three]
  have hL : ∀ x ∈ box ρ, θ ≤ realRate x → realRate x ≤ 4 * lobachevsky (π / 6) ∧
      0 ≤ π + p * (x.2 - x.1) / 2 ∧ π + p * (x.2 - x.1) / 2 ≤ 2 * π := by
    intro x hx hθx
    obtain ⟨h1, h2⟩ := hin x hx hθx
    have n1 : 0 ≤ x.1 := by linarith [hρ.1, h1.1]
    have n2 : 0 ≤ x.2 := by linarith [hρ.1, h2.1]
    rw [realRate_eq n1 n2] at hθx ⊢
    obtain ⟨l, u⟩ := abs_le.1 (hstrip x.1 ⟨n1, h1.2.le⟩ x.2 ⟨n2, h2.2.le⟩ hθx)
    exact ⟨by linarith [Hyperbolic.lobachevsky_le_pi_div_six n1 h1.2.le,
      Hyperbolic.lobachevsky_le_pi_div_six n2 h2.2.le], by linarith, by linarith⟩
  have hθς : θ < (potential p α β).re := hθab.trans_lt
    (h.re_lob_add_lt (by omega) ha hb (by rw [hab]; ring))
  refine ⟨ρ, θ, ⟨hρ, hθς, ?_, ?_, hcorner,
    hθς.trans_le h.re_potential_le_realRate, h.isShiftable_main hρ.1 hθς hq hin hL, ?_⟩⟩
  · intro x hx hθx
    obtain ⟨h1, h2⟩ := hin x hx hθx
    rw [box, interior_prod_eq, interior_Icc]
    exact ⟨⟨by linarith [h1.1, hρ.1], by linarith [h1.2, hρ.1]⟩,
      ⟨by linarith [h2.1, hρ.1], by linarith [h2.2, hρ.1]⟩⟩
  · intro t ht
    have := Hyperbolic.lobachevsky_nonneg (show 0 ≤ π - t by linarith [ht.2, hρ.1])
      (by linarith [ht.1, hρ.1])
    rw [Hyperbolic.lobachevsky_pi_sub] at this
    linarith
  · intro ε hε
    obtain ⟨k, l, m, n, hm, hn, hmn, -, e1, e2⟩ := exists_quarterTurns p ε
    refine ⟨k, l, ?_⟩
    rw [e1, e2]
    exact exists_isShiftable_quarter hp hρ.1 hm hn hmn (by linarith) hθς
      hq hslack hin hL

end WRT.FigureEightAsymptotics

end
