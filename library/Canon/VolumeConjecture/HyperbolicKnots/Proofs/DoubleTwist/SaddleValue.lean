import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.SaddleExistence

/-!
# The value of the saddle of a double twist knot

The real part of the potential of the double twist knot `J(k, l)` is a sum over two octahedra.  With
the same real part `x` in both of them and the heights `t₁`, `t₂` it is

`g x t₁ + g x t₂ - π (Q₁ t₁ + Q₂ t₂)`, where `Q₁, Q₂ = k x - 1 ± 1 / l`

and `g = rateLevel`.  For a suitable `x` this is at least `3 / 4` for all heights.  So there is a
saddle, and its value is at least `3 / 4`.

## Main results

* `KashaevVolumeConjecture.DoubleTwist.le_rateLevel_add`: lower bounds for one octahedron.
* `KashaevVolumeConjecture.DoubleTwist.exists_saddle_of_abs`: the saddle and its value.
-/

noncomputable section

open Set Hyperbolic KashaevVolumeConjecture.TwistKnots
open WRT.FigureEightAsymptotics (height)
open scoped Real

namespace KashaevVolumeConjecture.DoubleTwist

variable {θ x y : ℝ}

/-- A primitive of `2 arctan`. -/
theorem hasDerivAt_mul_arctan (r : ℝ) :
    HasDerivAt (fun r => 2 * r * Real.arctan r - Real.log (1 + r ^ 2)) (2 * Real.arctan r) r := by
  have h : (1 + r ^ 2 : ℝ) ≠ 0 := by positivity
  refine ((((hasDerivAt_id' r).const_mul 2).mul (Real.hasDerivAt_arctan r)).sub
    (((hasDerivAt_pow 2 r).const_add 1).log h)).congr_deriv ?_
  field_simp
  ring

/-- The primitive of `2 arctan` lies above its tangent at `1`. -/
theorem le_mul_arctan_sub_log (r : ℝ) :
    π / 2 * r - Real.log 2 ≤ 2 * r * Real.arctan r - Real.log (1 + r ^ 2) := by
  have hd : ∀ r : ℝ, HasDerivAt (fun r => 2 * r * Real.arctan r - Real.log (1 + r ^ 2) -
      π / 2 * r) (2 * (Real.arctan r - Real.arctan 1)) r := fun r =>
    ((hasDerivAt_mul_arctan r).sub ((hasDerivAt_id' r).const_mul (π / 2))).congr_deriv
      (by rw [Real.arctan_one]; ring)
  have hc := fun r => (hd r).continuousAt
  have h : 2 * 1 * Real.arctan 1 - Real.log (1 + 1 ^ 2) - π / 2 * 1 ≤
      2 * r * Real.arctan r - Real.log (1 + r ^ 2) - π / 2 * r := by
    rcases le_total r 1 with h | h
    · refine antitoneOn_of_deriv_nonpos (convex_Iic 1) (fun r _ => (hc r).continuousWithinAt)
        (fun r _ => (hd r).differentiableAt.differentiableWithinAt) (fun r hr => ?_) h
        self_mem_Iic h
      rw [interior_Iic] at hr
      rw [(hd r).deriv]
      linarith [Real.arctan_strictMono hr]
    · refine monotoneOn_of_deriv_nonneg (convex_Ici 1) (fun r _ => (hc r).continuousWithinAt)
        (fun r _ => (hd r).differentiableAt.differentiableWithinAt) (fun r hr => ?_) self_mem_Ici
        h h
      rw [interior_Ici] at hr
      rw [(hd r).deriv]
      linarith [Real.arctan_strictMono hr]
  rw [Real.arctan_one] at h
  norm_num at h
  linarith

/-- The sum of the heights at `θ` and `π / 2 - θ` is at least its real value, and it grows with the
imaginary part. -/
theorem le_height_add_height (h0 : 0 < θ) (h1 : θ < π / 4) (s : ℝ) :
    2 * (lobachevsky θ + lobachevsky (π / 2 - θ)) + π / 2 * |s| - θ * Real.log 2 ≤
      height θ s + height (π / 2 - θ) s := by
  have hπ := Real.pi_pos
  have m1 : θ ∈ Icc 0 π := ⟨h0.le, by linarith⟩
  have m2 : π / 2 - θ ∈ Icc 0 π := ⟨by linarith, by linarith⟩
  wlog hs : 0 ≤ s generalizing s
  · have h := this (-s) (by linarith)
    rwa [abs_neg, WRT.FigureEightAsymptotics.height_neg m1,
      WRT.FigureEightAsymptotics.height_neg m2] at h
  have hd : ∀ s : ℝ, HasDerivAt (fun s => height θ s + height (π / 2 - θ) s -
      θ * (2 * (s / θ) * Real.arctan (s / θ) - Real.log (1 + (s / θ) ^ 2)))
      (2 * Real.arctan (Real.sinh (2 * s) / Real.sin (2 * θ)) - 2 * Real.arctan (s / θ)) s := by
    intro s
    have e := arg_sub_arg (X := π / 2 - 2 * θ) ⟨by linarith, by linarith⟩ (2 * s)
    rw [Real.cos_pi_div_two_sub, show π / 4 - (π / 2 - 2 * θ) / 2 = θ by ring,
      show π / 4 + (π / 2 - 2 * θ) / 2 = π / 2 - θ by ring, mul_div_cancel_left₀ s two_ne_zero,
      WRT.FigureEightAsymptotics.arg_sin_neg m2, sub_neg_eq_add] at e
    refine (((WRT.FigureEightAsymptotics.hasDerivAt_height_snd h0 (by linarith) s).add
      (WRT.FigureEightAsymptotics.hasDerivAt_height_snd (x := π / 2 - θ) (by linarith)
        (by linarith) s)).sub
      (((hasDerivAt_mul_arctan (s / θ)).comp s ((hasDerivAt_id' s).div_const θ)).const_mul
        θ)).congr_deriv ?_
    rw [← mul_add, e]
    field_simp
  have h := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => (hd s).differentiableAt.differentiableWithinAt) (fun s hs => ?_) self_mem_Ici hs hs
  · have h2 := mul_le_mul_of_nonneg_left (le_mul_arctan_sub_log (s / θ)) h0.le
    simp only [WRT.FigureEightAsymptotics.height_zero_right, zero_div] at h
    norm_num at h
    have e : θ * (π / 2 * (s / θ) - Real.log 2) = π / 2 * s - θ * Real.log 2 := by field_simp
    rw [e] at h2
    rw [abs_of_nonneg hs]
    linarith
  · rw [interior_Ici] at hs
    rw [(hd s).deriv, sub_nonneg]
    refine mul_le_mul_of_nonneg_left (Real.arctan_strictMono.monotone ?_) zero_le_two
    have h2 : 0 < Real.sin (2 * θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hs := mem_Ioi.1 hs
    have h3 := Real.sin_le (x := 2 * θ) (by linarith)
    have h4 := Real.self_le_sinh_iff.2 (show 0 ≤ 2 * s by linarith)
    rw [div_le_div_iff₀ h0 h2]
    nlinarith

/-- A lower bound of the sum of the values of Lobachevsky's function at `θ` and `π / 2 - θ`. -/
theorem le_lobachevsky_add (h0 : 0 < θ) (h1 : θ ≤ 1 / 2) :
    θ * (1 - Real.log θ) - θ ^ 3 / 8 ≤ lobachevsky θ + lobachevsky (π / 2 - θ) := by
  have h2 := (lobachevsky_bounds h0 (by linarith)).1
  have h3 := (lobachevsky_bounds (θ := 2 * θ) (by linarith) (by linarith)).2
  have h4 := lobachevsky_two_mul θ
  rw [show θ + π / 2 = -(π / 2 - θ) + π by ring, lobachevsky_add_pi, lobachevsky_neg] at h4
  rw [Real.log_mul two_ne_zero (by linarith), Real.log_mul two_ne_zero h0.ne'] at h3
  rw [Real.log_mul two_ne_zero h0.ne'] at h2
  have h5 : 0 ≤ θ ^ 3 * (1 / 4 - θ ^ 2) := mul_nonneg (by positivity) (by nlinarith)
  have h6 : 0 ≤ θ ^ 3 * (1 / 16 - θ ^ 4) :=
    mul_nonneg (by positivity) (by nlinarith [sq_nonneg θ])
  nlinarith

/-- **Lower bounds for one octahedron**, without and with a linear term in the height. -/
theorem le_rateLevel_add {c : ℝ} (hx : x ∈ Ioo 0 (1 / 2)) (h : 1 / 4 - x / 2 = c)
    (h1 : π * c ≤ 1 / 2) (hy : |y| ≤ x) (t : ℝ) :
    2 * c * (1 - Real.log (π * c)) - c * (π * c) ^ 2 / 4 ≤ rateLevel y t ∧
      2 * c * (1 - Real.log (π * c)) - c * (π * c) ^ 2 / 4 - c * Real.log 2 + π * |t| / 4 ≤
        rateLevel y t := by
  have hπ := Real.pi_pos
  have h0 : 0 < π * c := mul_pos hπ (by linarith [hx.2])
  have h2 : π * c < π / 4 := by nlinarith [hx.1]
  have h3 := le_lobachevsky_add h0 h1
  have e : π * rateLevel x t =
      height (π * c) (π * t / 2) + height (π / 2 - π * c) (π * t / 2) := by
    rw [rateLevel, level, ← h, show π / 4 + π * x / 2 = π / 2 - π * (1 / 4 - x / 2) by ring,
      show π / 4 - π * x / 2 = π * (1 / 4 - x / 2) by ring]
    field_simp
    ring
  have h4 := WRT.FigureEightAsymptotics.height_zero_le (x := π * c) ⟨h0.le, by linarith⟩
    (π * t / 2)
  have h5 := WRT.FigureEightAsymptotics.height_zero_le (x := π / 2 - π * c)
    ⟨by linarith, by linarith⟩ (π * t / 2)
  have h6 := le_height_add_height h0 h2 (π * t / 2)
  rw [abs_div, abs_mul, abs_of_pos hπ, abs_two] at h6
  have h7 := (strictConcaveOn_rateLevel t).concaveOn.min_le_of_mem_Icc (x := -x) (y := x)
    ⟨by linarith [hx.2], by linarith [hx.1]⟩ ⟨by linarith [hx.1], hx.2.le⟩ (abs_le.1 hy)
  rw [rateLevel_neg_left, min_self] at h7
  constructor <;> refine (le_of_mul_le_mul_left ?_ hπ).trans h7 <;> rw [e] <;> linarith

/-- An upper bound of a logarithm from a power. -/
theorem log_le_of_pow_le {m n : ℕ} (h0 : 0 < θ) (h : θ ^ n ≤ (2 ^ m)⁻¹) :
    n * Real.log θ ≤ -(m * Real.log 2) := by
  have := Real.log_le_log (by positivity) h
  rwa [Real.log_inv, Real.log_pow, Real.log_pow] at this

/-- The value of one octahedron is smaller. -/
theorem rateLevel_zero_lt : rateLevel 0 0 < 3 / 4 := by
  have hπ := Real.pi_gt_three
  have h1 := lobachevsky_le_pi_div_six (x := π / 4) (by positivity) (by linarith)
  have h2 := lobachevsky_pi_div_six_lt
  rw [rateLevel, level]
  simp only [mul_zero, zero_div, add_zero, sub_zero, WRT.FigureEightAsymptotics.height_zero_right]
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- **The saddle of `J(k, l)`** exists and has a value of at least `3 / 4`. -/
theorem exists_saddle_of_abs {k l : ℤ} (h : |k| = 3 ∧ 6 ≤ |l| ∨ 4 ≤ |k| ∧ 4 ≤ |l|) :
    ∃ w₁ w₂, IsCritical k l 1 1 w₁ w₂ ∧ π * (3 / 4) ≤ shapeValue w₁ + shapeValue w₂ := by
  have hπ := Real.pi_pos
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have h3 := Real.log_two_gt_d9
  have h4 := Real.log_two_lt_d9
  have hq : ∀ {q c : ℝ} (t : ℝ), |q| ≤ c → π * (q * t) ≤ π * (c * |t|) := fun t hq => by
    refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) hπ.le
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hq (abs_nonneg t)
  have hl0 : (l : ℝ) ≠ 0 := fun h0 => by
    rw [Int.cast_eq_zero.1 h0] at h
    norm_num at h
  suffices H : ∃ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), |k * x - 1| + |1 / (l : ℝ)| < 1 / 2 ∧
      ∀ t₁ t₂ : ℝ, 3 / 4 ≤ rateLevel x t₁ + rateLevel x t₂ -
        π * ((k * x - 1 + 1 / l) * t₁ + (k * x - 1 - 1 / l) * t₂) by
    obtain ⟨x, hx, hQ, hlow⟩ := H
    have e : (k * (x + x) / 2 - 1 : ℝ) = k * x - 1 := by ring
    refine exists_saddle (x₀ := (x, x)) hl0 ⟨hx, hx⟩ ?_ rateLevel_zero_lt fun t => ?_
    · simpa [e] using hQ
    · refine (hlow t.1 t.2).trans_eq ?_
      rw [bandLevel]
      ring
  rcases h with ⟨hk, hl⟩ | ⟨hk, hl⟩
  · have hlog : 10 * Real.log (π * (7 / 72)) ≤ -(17 * Real.log 2) := by
      have := log_le_of_pow_le (m := 17) (n := 10) (by positivity : 0 < π * (7 / 72))
        ((pow_le_pow_left₀ (by positivity) (by linarith : π * (7 / 72) ≤ 0.30544) 10).trans
          (by norm_num))
      exact_mod_cast this
    have hsq : (π * (7 / 72)) ^ 2 ≤ 0.0933 := by nlinarith
    have hk' : |(k : ℝ)| = 3 := by exact_mod_cast hk
    have hl' : |(1 / l : ℝ)| ≤ 1 / 6 := by
      rw [abs_div, abs_one]
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hl)
    have hx : |(k * (11 / 108) : ℝ)| ≤ 11 / 36 := by rw [abs_mul, hk']; norm_num [abs_of_pos]
    have hB : ∀ t : ℝ, 0.421 ≤ rateLevel (k * (11 / 108)) t ∧
        0.353 + π * |t| / 4 ≤ rateLevel (k * (11 / 108)) t := fun t => by
      obtain ⟨h5, h6⟩ := le_rateLevel_add (x := 11 / 36) (c := 7 / 72) (by norm_num) (by norm_num)
        (by linarith) hx t
      constructor <;> linarith
    have e : (k * (k * (11 / 108)) - 1 : ℝ) = -(1 / 12) := by
      have := sq_abs (k : ℝ)
      rw [hk'] at this
      linarith
    obtain ⟨h5, h6⟩ := abs_le.1 hx
    refine ⟨k * (11 / 108), ⟨by linarith, by linarith⟩, ?_, fun t₁ t₂ => ?_⟩ <;> rw [e]
    · rw [abs_neg, abs_of_pos (by norm_num)]
      linarith
    obtain ⟨h5, h6⟩ := hB t₁
    obtain ⟨h7, h8⟩ := hB t₂
    obtain ⟨h9, h10⟩ := abs_le.1 hl'
    generalize (1 / l : ℝ) = s at *
    rcases le_total 0 s with hs | hs
    · have a1 := hq (q := -(1 / 12) + s) (c := 1 / 12) t₁ (abs_le.2 ⟨by linarith, by linarith⟩)
      have a2 := hq (q := -(1 / 12) - s) (c := 1 / 4) t₂ (abs_le.2 ⟨by linarith, by linarith⟩)
      linarith
    · have a1 := hq (q := -(1 / 12) + s) (c := 1 / 4) t₁ (abs_le.2 ⟨by linarith, by linarith⟩)
      have a2 := hq (q := -(1 / 12) - s) (c := 1 / 12) t₂ (abs_le.2 ⟨by linarith, by linarith⟩)
      linarith
  · have hlog : 3 * Real.log (π * (1 / 8)) ≤ -(4 * Real.log 2) := by
      have := log_le_of_pow_le (m := 4) (n := 3) (by positivity : 0 < π * (1 / 8))
        ((pow_le_pow_left₀ (by positivity) (by linarith : π * (1 / 8) ≤ 0.393) 3).trans
          (by norm_num))
      exact_mod_cast this
    have hsq : (π * (1 / 8)) ^ 2 ≤ 0.16 := by nlinarith
    have hinv : ∀ {n : ℤ}, 4 ≤ |n| → |(1 / n : ℝ)| ≤ 1 / 4 := fun hn => by
      rw [abs_div, abs_one]
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
    have hB : ∀ t : ℝ, 3 / 8 + π * |t| / 4 ≤ rateLevel (1 / k) t := fun t => by
      obtain ⟨-, h6⟩ := le_rateLevel_add (x := 1 / 4) (c := 1 / 8) (by norm_num) (by norm_num)
        (by linarith) (hinv hk) t
      linarith
    obtain ⟨h5, h6⟩ := abs_le.1 (hinv hk)
    have h0 : (k : ℝ) ≠ 0 := fun h => by
      rw [Int.cast_eq_zero.1 h] at hk
      norm_num at hk
    refine ⟨1 / k, ⟨by linarith, by linarith⟩, ?_, fun t₁ t₂ => ?_⟩ <;> rw [mul_one_div_cancel h0]
    · rw [sub_self, abs_zero]
      linarith [hinv hl]
    · have a1 := hq t₁ (hinv hl)
      have a2 := hq t₂ ((abs_neg _).trans_le (hinv hl))
      linarith [hB t₁, hB t₂]

end KashaevVolumeConjecture.DoubleTwist

end
