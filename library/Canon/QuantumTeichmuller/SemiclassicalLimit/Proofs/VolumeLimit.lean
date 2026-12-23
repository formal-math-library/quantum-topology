import Canon.Lemmas.QuantisationTheory.FiveTwoIntegral.Limit
import Canon.VolumeConjecture.KashaevExpansion.Proofs.FiveTwo.Volume

/-!
# The decay rate of the state integral of `5₂`

`J(ℏ, 0)` of the knot `5₂` has the modulus of the state integral `I_{1,3}(b)`, which decays as
`b → 0⁺` at the rate of the hyperbolic volume of the complement: the third part of the
semiclassical limit of Andersen and Kashaev.

## Main results

* `QuantisationTheory.FiveTwo.tendsto_log_norm_value_fiveTwo`: the rate in the parameter `b`.
* `QuantisationTheory.FiveTwo.tendsto_log_norm_value_hbar`: the rate in `ℏ = (b + b⁻¹) ^ (-2)`.
-/

open Filter Topology Complex AndersenKashaev
open scoped Real Manifold

noncomputable section

namespace QuantisationTheory.FiveTwo

open Canon.FiveTwo (IsSaddle logTerm potential)

variable {t₀ u₀ : ℂ}

/-- The height over `2π` of the saddle of the state integral, and the saddle itself, from a saddle
of the potential of `5₂`. -/
theorem saddle_eq (hs : IsSaddle t₀ u₀) :
    onLine (3 * (π * t₀.re)) (-(2 * π * u₀.im)) = 2 * π * I * (u₀ - 1 / 2) := by
  have := hs.angle_eq
  have e : 2 * π * u₀.re - π = 3 * (π * t₀.re) := by linarith
  apply Complex.ext
  · simp
  · simp [mul_sub, ← e]
    ring

/-- The height of the saddle lies in `(0, π)`. -/
theorem saddleHeight_bounds (hs : IsSaddle t₀ u₀) :
    0 < 3 * (π * t₀.re) ∧ 3 * (π * t₀.re) < π := by
  obtain ⟨h1, h2⟩ := hs.re_fst
  constructor <;> nlinarith [Real.pi_pos]

/-- A saddle of the potential of `5₂` gives a critical point of the exponent. -/
theorem slope_saddle (hs : IsSaddle t₀ u₀) :
    slope (onLine (3 * (π * t₀.re)) (-(2 * π * u₀.im))) = 0 := by
  obtain ⟨h0, h1⟩ := saddleHeight_bounds hs
  set u := onLine (3 * (π * t₀.re)) (-(2 * π * u₀.im)) with hu
  have hlog : log (1 + exp u) = π * I * t₀ := by
    rw [← hs.logTerm_snd, logTerm, hu, saddle_eq hs]
    congr 1
    rw [mul_sub, exp_sub, show 2 * (π : ℂ) * I * (1 / 2) = π * I by ring, exp_pi_mul_I]
    ring
  have hexp : exp u = exp (3 * (π * I * t₀)) := by
    have e1 : 1 + exp u = exp (π * I * t₀) := by
      rw [← hlog, exp_log (slitPlane_ne_zero (one_add_exp_mem_slitPlane
        (by rw [hu, onLine_im, abs_of_pos h0]; exact h1)))]
    have := hs.cube_root
    rw [← exp_nat_mul] at this
    push_cast at this
    linear_combination e1 - this
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 hexp
  have him := congrArg im hn
  simp [hu] at him
  rw [him] at hn
  rw [slope, hlog, hn]
  push_cast
  ring

/-- The real part of the zeroth moment is that of the normalised dilogarithm of `5₂`. -/
theorem re_sinhMoment_zero_eq {u : ℂ} (hu : |u.im| < π) :
    (sinhMoment 0 u).re = (Canon.QuantumDilog.dilog (1 / 2 - I * u / (2 * π))).re -
      (Canon.QuantumDilog.dilog (1 / 2)).re := by
  have hπ := Real.pi_pos
  set G : ℂ → ℂ := fun v => Canon.QuantumDilog.dilog (1 / 2 - I * v / (2 * π)) - sinhMoment 0 v with hG
  have hd : ∀ v : ℂ, |v.im| < π → HasDerivAt G 0 v := fun v hv => by
    have hre : (1 / 2 - I * v / (2 * π) : ℂ).re = 1 / 2 + v.im / (2 * π) := by
      rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring, sub_re, div_ofReal_re]
      simp
      ring
    obtain ⟨v1, v2⟩ := abs_lt.1 hv
    have b1 : -(1 / 2) < v.im / (2 * π) := by rw [lt_div_iff₀ (by positivity)]; linarith
    have b2 : v.im / (2 * π) < 1 / 2 := by rw [div_lt_iff₀ (by positivity)]; linarith
    refine (((Canon.FiveTwo.hasDerivAt_dilog (t := 1 / 2 - I * v / (2 * π))
      (by rw [hre]; linarith) (by rw [hre]; linarith)).comp v
      ((((hasDerivAt_id' v).const_mul I).div_const _).const_sub _)).sub
      (hasDerivAt_sinhMoment_zero hv)).congr_deriv ?_
    have hπ' : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
    have hlt : logTerm (1 / 2 - I * v / (2 * π)) = log (1 + exp v) := by
      rw [logTerm, show 2 * (π : ℂ) * I * (1 / 2 - I * v / (2 * π)) = π * I + v by
        field_simp; linear_combination (-v) * I_sq, exp_add, exp_pi_mul_I]
      congr 1
      ring
    rw [hlt]
    ring
  have hconv : Convex ℝ {v : ℂ | |v.im| < π} := by
    have : {v : ℂ | |v.im| < π} = {v : ℂ | -π < v.im} ∩ {v : ℂ | v.im < π} := by
      ext v; simp [abs_lt]
    rw [this]
    exact (convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)
  have hopen : IsOpen {v : ℂ | |v.im| < π} := isOpen_lt (by fun_prop) continuous_const
  have h0 : G u = G 0 := hopen.is_const_of_deriv_eq_zero hconv.isPreconnected
    (fun v hv => (hd v hv).differentiableAt.differentiableWithinAt)
    (fun v hv => (hd v hv).deriv) hu (by simp [hπ])
  have := congrArg re h0
  simp only [hG, mul_zero, zero_div, sub_zero, sub_re, sinhMoment_zero_zero] at this
  simp at this ⊢
  linarith

/-- At the saddle the real part of the exponent is minus that of the potential. -/
theorem re_exponent_saddle (hs : IsSaddle t₀ u₀) :
    2 * π * (exponent (onLine (3 * (π * t₀.re)) (-(2 * π * u₀.im)))).re =
      -(2 * π * (potential t₀ u₀).re) := by
  obtain ⟨h0, h1⟩ := saddleHeight_bounds hs
  obtain ⟨hu, hu'⟩ := hs.re_snd
  have hπ := Real.pi_pos
  have hπ' : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
  have hS := re_sinhMoment_zero_eq (u := onLine (3 * (π * t₀.re)) (-(2 * π * u₀.im)))
    (by rw [onLine_im, abs_of_pos h0]; exact h1)
  rw [show 1 / 2 - I * onLine (3 * (π * t₀.re)) (-(2 * π * u₀.im)) / (2 * π) = u₀ by
    rw [saddle_eq hs]; field_simp; linear_combination (-2 * u₀ + 1) * I_sq] at hS
  have hd := Canon.FiveTwo.re_dilog (t := u₀) (by linarith) (by linarith) (by linarith)
  have hlog : (logTerm u₀).im = π * t₀.re := by simp [hs.logTerm_snd]
  rw [hlog] at hd
  have hb := hs.angle_eq
  rw [hs.two_pi_mul_re_potential]
  set a := π * t₀.re with ha
  rw [show 2 * π * u₀.re = -(π - 3 * a) + π + π by linarith, Canon.lobachevsky_add_pi,
    Canon.lobachevsky_add_pi, Canon.lobachevsky_neg, Canon.lobachevsky_neg,
    show π - (-(π - 3 * a) + π + π) + a = -(2 * a) by ring, Canon.lobachevsky_neg] at hd
  have hE : (exponent (onLine (3 * a) (-(2 * π * u₀.im)))).re =
      3 * (sinhMoment 0 (onLine (3 * a) (-(2 * π * u₀.im)))).re - 3 * a * u₀.im := by
    rw [exponent, show (I : ℂ) * onLine (3 * a) (-(2 * π * u₀.im)) ^ 2 / (4 * π) =
      ((1 / (4 * π) : ℝ) : ℂ) * (I * onLine (3 * a) (-(2 * π * u₀.im)) ^ 2) by
        push_cast; ring]
    simp [pow_two]
    field_simp
    ring
  rw [hE, hS, hd]
  field_simp
  ring

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- For a knot `5₂` the state integral `I_{1,3}(b)` is not zero for small `b` and decays at the
rate of the hyperbolic volume of the complement.

Route: the steepest descent of Andersen and Kashaev, along the horizontal line through the saddle
(`QuantisationTheory.FiveTwo.tendsto_log_norm_value`); the value at the saddle is the volume by
`VolumeConjecture.Expansion.FiveTwo.isHyperbolic_and_volume`. -/
theorem tendsto_log_norm_value_fiveTwo (hK : Knot.IsFiveTwo K) {ε : ℝ → ℝ}
    (hε : ∀ᶠ b in 𝓝[>] (0 : ℝ), 0 < ε b ∧ ε b < (b + b⁻¹) / 2) :
    (∀ᶠ b in 𝓝[>] (0 : ℝ), StateIntegral.value 1 3 b (ε b) ≠ 0) ∧
      Tendsto (fun b : ℝ => 2 * π * b ^ 2 * Real.log ‖StateIntegral.value 1 3 b (ε b)‖)
        (𝓝[>] 0) (𝓝 (-(Hyperbolic.volume ↥K.complement).toReal)) := by
  obtain ⟨t₀, u₀, hs⟩ := Canon.FiveTwo.exists_saddle
  obtain ⟨-, hvol⟩ := VolumeConjecture.Expansion.FiveTwo.isHyperbolic_and_volume hK hs
  obtain ⟨h0, h1⟩ := saddleHeight_bounds hs
  have h := tendsto_log_norm_value h0 h1 (slope_saddle hs) hε
  rw [re_exponent_saddle hs] at h
  rw [hvol]
  have e : (3 * (π : ℂ) * I / 8).re = 0 := by simp
  rw [sub_re, e, sub_zero]
  exact h

/-- The parameter `b` in `(0, 1]` with `(b + b⁻¹) ^ (-2) = ħ`. -/
def paramOfHbar (ħ : ℝ) : ℝ :=
  ((√ħ)⁻¹ - √(ħ⁻¹ - 4)) / 2

/-- For small `ħ` the parameter lies in `(0, 1]` and gives back `ħ`. -/
theorem paramOfHbar_spec {ħ : ℝ} (h0 : 0 < ħ) (h4 : ħ ≤ 1 / 4) :
    0 < paramOfHbar ħ ∧ paramOfHbar ħ ≤ 1 ∧ paramOfHbar ħ ≤ √ħ * 2 ∧
      ((paramOfHbar ħ + (paramOfHbar ħ)⁻¹) ^ 2)⁻¹ = ħ := by
  have hs : 0 < √ħ := Real.sqrt_pos.2 h0
  have hsq : √ħ * √ħ = ħ := Real.mul_self_sqrt h0.le
  set Q : ℝ := (√ħ)⁻¹ with hQ
  have hQ2 : Q ^ 2 = ħ⁻¹ := by rw [hQ, inv_pow, sq, hsq]
  have h4' : 4 ≤ ħ⁻¹ := by rw [le_inv_comm₀ (by norm_num) h0]; norm_num at h4 ⊢; linarith
  set r : ℝ := √(ħ⁻¹ - 4) with hr
  have hr2 : r * r = ħ⁻¹ - 4 := Real.mul_self_sqrt (by linarith)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hQ0 : 0 < Q := inv_pos.2 hs
  have hlt : r < Q := by nlinarith
  have hp : paramOfHbar ħ = (Q - r) / 2 := rfl
  have hb0 : 0 < (Q - r) / 2 := by linarith
  have hprod : (Q - r) / 2 * ((Q + r) / 2) = 1 := by nlinarith
  rw [hp]
  refine ⟨hb0, by nlinarith, ?_, ?_⟩
  · have e : √ħ * 2 = 2 / Q := by rw [hQ, div_inv_eq_mul]; ring
    rw [e, le_div_iff₀ hQ0]
    nlinarith
  · rw [inv_eq_of_mul_eq_one_right hprod, show (Q - r) / 2 + (Q + r) / 2 = Q by ring, hQ2, inv_inv]

/-- The parameter tends to `0` from above with `ħ`. -/
theorem tendsto_paramOfHbar : Tendsto paramOfHbar (𝓝[>] 0) (𝓝[>] 0) := by
  have hev : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), 0 < ħ ∧ ħ ≤ 1 / 4 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with ħ h
    exact ⟨h.1, h.2.le⟩
  refine tendsto_nhdsWithin_iff.2 ⟨squeeze_zero' (hev.mono fun ħ h => (paramOfHbar_spec h.1 h.2).1.le)
    (hev.mono fun ħ h => (paramOfHbar_spec h.1 h.2).2.2.1) ?_,
    hev.mono fun ħ h => (paramOfHbar_spec h.1 h.2).1⟩
  exact ((Real.continuous_sqrt.mul continuous_const).tendsto' (0 : ℝ) 0 (by simp)).mono_left
    nhdsWithin_le_nhds

/-- For a knot `5₂` and any function with the modulus of `I_{1,3}` at small `ħ`, the rate
`2π ħ log |f(ħ)|` tends to minus the volume of the complement and `f` does not vanish there. -/
theorem tendsto_log_norm_value_hbar (hK : Knot.IsFiveTwo K) {ε : ℝ → ℝ}
    (hε : ∀ᶠ b in 𝓝[>] (0 : ℝ), 0 < ε b ∧ ε b < (b + b⁻¹) / 2) {f : ℝ → ℂ}
    (hf : ∀ᶠ ħ in 𝓝[>] (0 : ℝ),
      ‖f ħ‖ = ‖StateIntegral.value 1 3 (paramOfHbar ħ) (ε (paramOfHbar ħ))‖) :
    (∀ᶠ ħ in 𝓝[>] (0 : ℝ), f ħ ≠ 0) ∧
      Tendsto (fun ħ : ℝ => 2 * π * ħ * Real.log ‖f ħ‖) (𝓝[>] 0)
        (𝓝 (-(Hyperbolic.volume ↥K.complement).toReal)) := by
  obtain ⟨hne, hlim⟩ := tendsto_log_norm_value_fiveTwo hK hε
  refine ⟨?_, ?_⟩
  · filter_upwards [tendsto_paramOfHbar.eventually hne, hf] with ħ h e hz
    rw [hz, norm_zero, eq_comm, norm_eq_zero] at e
    exact h e
  · have hratio : Tendsto (fun b : ℝ => ((b + b⁻¹) ^ 2)⁻¹ / b ^ 2) (𝓝[>] 0) (𝓝 1) := by
      have : Tendsto (fun b : ℝ => ((b ^ 2 + 1) ^ 2)⁻¹) (𝓝[>] 0) (𝓝 1) :=
        (Continuous.tendsto' (Continuous.inv₀ (by fun_prop) fun b => by positivity) (0 : ℝ) 1
          (by norm_num)).mono_left nhdsWithin_le_nhds
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with b hb
      have hb' : b ≠ 0 := ne_of_gt hb
      field_simp
    have h := (hratio.mul hlim).comp tendsto_paramOfHbar
    rw [one_mul] at h
    refine h.congr' ?_
    filter_upwards [hf, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with ħ e h4
    obtain ⟨hb, -, -, hħ⟩ := paramOfHbar_spec h4.1 h4.2.le
    simp only [Function.comp_apply]
    rw [hħ, e]
    field_simp

end QuantisationTheory.FiveTwo

end
