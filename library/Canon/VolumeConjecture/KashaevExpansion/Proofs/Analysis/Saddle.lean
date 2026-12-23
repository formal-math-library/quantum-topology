import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.Dominated
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The saddle point method to all orders

Let `f` be holomorphic near a compact chart `z₀ + S` of real directions, `S` a neighbourhood of
the origin in `ℝᵏ`, with a critical point at `z₀` and `Re f (z₀ + x) ≤ Re f z₀ - c ‖x‖²` on the
chart.  If the exponents `h N` are `N f + ∑ aᵢ N⁻ⁱ` to every order, uniformly on the chart, then
`N ^ (k / 2) ∫ exp (h N x - N f z₀)` has an expansion in powers of `N⁻¹` to every order, with
leading coefficient `exp (a₀ z₀)` times the Gaussian integral of the second derivative.

The integrand is holomorphic in `t = N ^ (-1 / 2)` at each fixed point of the rescaled chart, on a
disc of radius about `(1 + ‖u‖) ^ (-3)`; so Taylor's formula in `t` gives the expansion, and
parity removes the odd powers.

## Main definitions

* `VolumeConjecture.Expansion.saddleForm f z₀ v`: half the second derivative along `v`.

## Main results

* `VolumeConjecture.Expansion.exists_saddle_expansion_of_tendsto`: the expansion, in real levels.
* `VolumeConjecture.Expansion.exists_saddle_expansion`: the expansion in natural numbers.
-/

noncomputable section

open Filter Topology Asymptotics MeasureTheory Metric Finset
open scoped ENNReal

namespace VolumeConjecture.Expansion

section OneVariable

variable {φ : ℂ → ℂ} {R m : ℝ}

/-- The second difference quotient at a critical point, away from it. -/
theorem dslope_dslope_of_ne (hφ0 : deriv φ 0 = 0) {t : ℂ} (ht : t ≠ 0) :
    dslope (dslope φ 0) 0 t = (φ t - φ 0) / t ^ 2 := by
  rw [dslope_of_ne _ ht, slope_def_field, dslope_of_ne _ ht, slope_def_field, dslope_same, hφ0]
  field_simp
  simp
  ring

/-- The second difference quotient is holomorphic. -/
theorem differentiableOn_dslope_dslope {U : Set ℂ} (hU : U ∈ 𝓝 (0 : ℂ))
    (hφ : DifferentiableOn ℂ φ U) : DifferentiableOn ℂ (dslope (dslope φ 0) 0) U :=
  (Complex.differentiableOn_dslope hU).2 ((Complex.differentiableOn_dslope hU).2 hφ)

/-- At a critical point it is half the second derivative. -/
theorem dslope_dslope_self {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (hφ : DifferentiableOn ℂ φ U) :
    dslope (dslope φ 0) 0 0 = iteratedDeriv 2 φ 0 / 2 := by
  set ψ := dslope φ 0
  have hψ : DifferentiableOn ℂ ψ U := (Complex.differentiableOn_dslope (hU.mem_nhds h0)).2 hφ
  have hψ' : ∀ s ∈ U, HasDerivAt ψ (deriv ψ s) s := fun s hs =>
    (hψ.differentiableAt (hU.mem_nhds hs)).hasDerivAt
  have e : φ = fun s => φ 0 + s * ψ s := funext fun s => by
    have := sub_smul_dslope φ 0 s
    rw [sub_zero, smul_eq_mul] at this
    rw [this]; ring
  have e1 : deriv φ =ᶠ[𝓝 0] fun s => ψ s + s * deriv ψ s :=
    (hU.eventually_mem h0).mono fun s hs => by
      rw [e]
      exact (((hasDerivAt_id s).mul (hψ' s hs)).const_add (φ 0)).deriv.trans (by simp)
  have e2 : HasDerivAt (fun s => ψ s + s * deriv ψ s) (2 * deriv ψ 0) 0 := by
    have h2 := (((hψ.deriv hU).differentiableAt (hU.mem_nhds h0))).hasDerivAt
    exact ((hψ' 0 h0).add ((hasDerivAt_id (0 : ℂ)).mul h2)).congr_deriv (by simp; ring)
  rw [iteratedDeriv_succ, iteratedDeriv_one, e1.deriv_eq, e2.deriv, dslope_same]
  ring

/-- Schwarz's estimate for the second difference quotient at a critical point. -/
theorem norm_dslope_dslope_sub_le (hR : 0 < R) {U : Set ℂ} (hU : IsOpen U)
    (hsub : closedBall 0 R ⊆ U) (hφ : DifferentiableOn ℂ φ U) (hφ0 : deriv φ 0 = 0)
    (hm : ∀ t ∈ closedBall (0 : ℂ) R, ‖φ t - φ 0‖ ≤ m) {t : ℂ} (ht : ‖t‖ ≤ R) :
    ‖dslope (dslope φ 0) 0 t - dslope (dslope φ 0) 0 0‖ ≤ 2 * m / R ^ 3 * ‖t‖ := by
  set q := dslope (dslope φ 0) 0
  have hq : DifferentiableOn ℂ q U :=
    differentiableOn_dslope_dslope (hU.mem_nhds (hsub (mem_closedBall_self hR.le))) hφ
  have hb : ∀ z ∈ closedBall (0 : ℂ) R, ‖q z‖ ≤ m / R ^ 2 := fun z hz => by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball 0 R) isBounded_ball
      ((hq.mono (by rwa [closure_ball _ hR.ne'])).diffContOnCl) (fun w hw => ?_)
      (by rwa [closure_ball _ hR.ne'])
    rw [frontier_ball _ hR.ne', mem_sphere_zero_iff_norm] at hw
    have hw0 : w ≠ 0 := norm_pos_iff.1 (hw ▸ hR)
    simp only [q, dslope_dslope_of_ne hφ0 hw0, norm_div, norm_pow, hw]
    exact div_le_div_of_nonneg_right (hm w (by simp [hw.le])) (by positivity)
  rcases lt_or_eq_of_le ht with h | h
  · have := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 2 * (m / R ^ 2))
      (hq.mono (ball_subset_closedBall.trans hsub)) (fun z hz => ?_) (mem_ball_zero_iff.2 h)
    · simp only [dist_eq_norm, sub_zero] at this
      exact this.trans_eq (by field_simp)
    · rw [mem_closedBall, dist_eq_norm]
      refine (norm_sub_le _ _).trans ?_
      linarith [hb z (ball_subset_closedBall hz), hb 0 (mem_closedBall_self hR.le)]
  · refine (norm_sub_le _ _).trans (le_trans (add_le_add (hb t (by simp [h.le]))
      (hb 0 (mem_closedBall_self hR.le))) (le_of_eq ?_))
    rw [h]
    field_simp
    ring

end OneVariable

variable {ι : Type*} [Fintype ι]

/-- A real vector as a complex one. -/
def realVec (x : ι → ℝ) : ι → ℂ := fun i => x i

theorem norm_realVec (x : ι → ℝ) : ‖realVec x‖ = ‖x‖ := by
  simp [realVec, Pi.norm_def, Complex.nnnorm_real]

omit [Fintype ι] in
theorem continuous_realVec : Continuous (realVec : (ι → ℝ) → ι → ℂ) := by
  unfold realVec; fun_prop

omit [Fintype ι] in
theorem realVec_smul (r : ℝ) (x : ι → ℝ) : realVec (r • x) = (r : ℂ) • realVec x := by
  ext i; simp [realVec]

/-- Half the second derivative of `f` at `z₀` along `v`. -/
def saddleForm (f : (ι → ℂ) → ℂ) (z₀ v : ι → ℂ) : ℂ :=
  iteratedDeriv 2 (fun t : ℂ => f (z₀ + t • v)) 0 / 2

/-- The integrand of the rescaled chart as a function of `t = N ^ (-1 / 2)`. -/
def rescaled (f : (ι → ℂ) → ℂ) (a : ℕ → (ι → ℂ) → ℂ) (z₀ : ι → ℂ) (n : ℕ) (t : ℂ) (u : ι → ℝ) :
    ℂ :=
  Complex.exp (dslope (dslope (fun s : ℂ => f (z₀ + s • realVec u)) 0) 0 t +
    ∑ i ∈ range (n + 1), a i (z₀ + t • realVec u) * t ^ (2 * i))

variable {U : Set (ι → ℂ)} {f : (ι → ℂ) → ℂ} {z₀ : ι → ℂ}

/-- Along every line through a critical point the derivative vanishes. -/
theorem deriv_line_eq_zero (hU : IsOpen U) (hz₀ : z₀ ∈ U) (hf : DifferentiableOn ℂ f U)
    (hcrit : fderiv ℂ f z₀ = 0) (v : ι → ℂ) : deriv (fun t : ℂ => f (z₀ + t • v)) 0 = 0 := by
  have h := (hf.differentiableAt (hU.mem_nhds hz₀)).hasFDerivAt
  rw [hcrit] at h
  have hl : HasDerivAt (fun t : ℂ => z₀ + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add z₀
  exact ((h.congr_of_eventuallyEq EventuallyEq.rfl).comp_hasDerivAt_of_eq 0 hl (by simp)).deriv

/-- Where the segment stays in the domain, the rescaled exponent is the difference quotient of
second order. -/
theorem rescaled_line_of_ne (hU : IsOpen U) (hz₀ : z₀ ∈ U) (hf : DifferentiableOn ℂ f U)
    (hcrit : fderiv ℂ f z₀ = 0) (v : ι → ℂ) {t : ℂ} (ht : t ≠ 0) :
    dslope (dslope (fun s : ℂ => f (z₀ + s • v)) 0) 0 t = (f (z₀ + t • v) - f z₀) / t ^ 2 := by
  rw [dslope_dslope_of_ne (deriv_line_eq_zero hU hz₀ hf hcrit v) ht]
  simp

/-- Changing the signs of `t` and of `u` together changes nothing. -/
theorem rescaled_neg (hU : IsOpen U) (hz₀ : z₀ ∈ U) (hf : DifferentiableOn ℂ f U)
    (hcrit : fderiv ℂ f z₀ = 0) (a : ℕ → (ι → ℂ) → ℂ) (n : ℕ) (t : ℂ) (u : ι → ℝ) :
    rescaled f a z₀ n t (-u) = rescaled f a z₀ n (-t) u := by
  have e : realVec (-u) = -realVec u := by ext i; simp [realVec]
  have e1 : ∀ s : ℂ, z₀ + s • realVec (-u) = z₀ + (-s) • realVec u := fun s => by
    rw [e, smul_neg, neg_smul]
  have he : ∀ i : ℕ, (-t) ^ (2 * i) = t ^ (2 * i) := fun i => (even_two_mul i).neg_pow t
  simp only [rescaled, e1, he]
  congr 2
  rcases eq_or_ne t 0 with rfl | ht
  · have hV : IsOpen {s : ℂ | z₀ + s • realVec u ∈ U} := hU.preimage (by fun_prop)
    have hW : IsOpen {s : ℂ | z₀ + (-s) • realVec u ∈ U} := hU.preimage (by fun_prop)
    rw [neg_zero, dslope_dslope_self (φ := fun s => f (z₀ + s • realVec u)) hV (by simpa using hz₀)
      (hf.comp (f := fun s : ℂ => z₀ + s • realVec u) (by fun_prop) fun s hs => hs),
      dslope_dslope_self (φ := fun s => f (z₀ + (-s) • realVec u)) hW (by simpa using hz₀)
      (hf.comp (f := fun s : ℂ => z₀ + (-s) • realVec u) (by fun_prop) fun s hs => hs),
      iteratedDeriv_comp_neg 2 (fun s : ℂ => f (z₀ + s • realVec u))]
    simp
  · have h1 := rescaled_line_of_ne hU hz₀ hf hcrit (realVec (-u)) ht
    simp only [e1] at h1
    rw [h1, rescaled_line_of_ne hU hz₀ hf hcrit (realVec u) (neg_ne_zero.2 ht), neg_sq]

/-- Negation of the direction alternates the Taylor coefficients. -/
theorem taylorCoeff_rescaled_neg (hU : IsOpen U) (hz₀ : z₀ ∈ U) (hf : DifferentiableOn ℂ f U)
    (hcrit : fderiv ℂ f z₀ = 0) (a : ℕ → (ι → ℂ) → ℂ) (n k : ℕ) (u : ι → ℝ) :
    taylorCoeff (rescaled f a z₀ n) k (-u) = (-1) ^ k * taylorCoeff (rescaled f a z₀ n) k u := by
  simp only [taylorCoeff, rescaled_neg hU hz₀ hf hcrit]
  rw [iteratedDeriv_comp_neg k (fun t => rescaled f a z₀ n t u), neg_zero, smul_eq_mul,
    mul_left_comm]

/-- Gaussians times powers of `1 + ‖u‖` are integrable. -/
theorem integrable_gaussian_mul_pow {c : ℝ} (hc : 0 < c) (j : ℕ) :
    Integrable fun u : ι → ℝ => Real.exp (-(c * ‖u‖ ^ 2)) * (1 + ‖u‖) ^ j := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : IsFiniteMeasure (volume : Measure (ι → ℝ)) :=
      ⟨(isCompact_singleton (x := (0 : ι → ℝ))).measure_lt_top.trans_le' (measure_mono
        fun x _ => Subsingleton.elim x 0)⟩
    exact (Continuous.continuousOn (by fun_prop)).integrableOn_compact
      (isCompact_singleton (x := (0 : ι → ℝ))) |>.integrable_of_ae_notMem_eq_zero
      (Eventually.of_forall fun x hx => absurd (Subsingleton.elim x 0) hx)
  have hk : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  set c' := c / (2 * Fintype.card ι) with hc'
  have hprod : Integrable fun u : ι → ℝ => ∏ i, Real.exp (-c' * u i ^ 2) :=
    Integrable.fintype_prod fun i => integrable_exp_neg_mul_sq (by positivity)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ r : ℝ, 0 ≤ r →
      (1 + r) ^ j ≤ C * Real.exp (c / 2 * r ^ 2) := by
    refine ⟨(j.factorial : ℝ) * Real.exp (1 + 1 / (2 * c)), fun r hr => ?_⟩
    have h1 := Real.pow_div_factorial_le_exp (x := 1 + r) (by positivity) j
    rw [div_le_iff₀ (by positivity)] at h1
    refine h1.trans ?_
    rw [mul_comm, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have hsq : 0 ≤ (c * r - 1) ^ 2 / (2 * c) := by positivity
    have e : (c * r - 1) ^ 2 / (2 * c) = c / 2 * r ^ 2 - r + 1 / (2 * c) := by
      field_simp; ring
    linarith
  refine (hprod.const_mul C).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc Real.exp (-(c * ‖u‖ ^ 2)) * (1 + ‖u‖) ^ j
      ≤ Real.exp (-(c * ‖u‖ ^ 2)) * (C * Real.exp (c / 2 * ‖u‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hC _ (norm_nonneg _)) (Real.exp_pos _).le
    _ = C * Real.exp (-(c / 2 * ‖u‖ ^ 2)) := by
        rw [mul_left_comm, ← Real.exp_add]; ring_nf
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (nonneg_of_mul_nonneg_left
          ((by positivity : (0 : ℝ) ≤ (1 + 0) ^ j).trans (hC 0 le_rfl)) (Real.exp_pos _))
        rw [← Real.exp_sum]
        refine Real.exp_le_exp.2 ?_
        simp only [neg_mul, sum_neg_distrib, ← mul_sum, neg_le_neg_iff]
        calc c' * ∑ i, u i ^ 2 ≤ c' * ∑ _i : ι, ‖u‖ ^ 2 := by
              refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity)
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using norm_le_pi_norm u i) 2
          _ = _ := by
              rw [sum_const, card_univ, nsmul_eq_mul, hc']
              field_simp

variable {S : Set (ι → ℝ)} {a : ℕ → (ι → ℂ) → ℂ} {c : ℝ}

/-- **The saddle point method to all orders, for real levels.**  The levels `lev N` tend to
infinity along a filter; the coefficients serve all of it. -/
theorem exists_saddle_expansion_of_tendsto {τ : Type*} {l : Filter τ} [l.NeBot] {lev : τ → ℝ}
    {h : τ → (ι → ℝ) → ℂ} (hlev : Tendsto lev l atTop) (hU : IsOpen U) (hS : IsCompact S)
    (hS0 : S ∈ 𝓝 0) (hSU : ∀ x ∈ S, z₀ + realVec x ∈ U) (hf : DifferentiableOn ℂ f U)
    (hcrit : fderiv ℂ f z₀ = 0) (hc : 0 < c)
    (hmax : ∀ x ∈ S, (f (z₀ + realVec x)).re ≤ (f z₀).re - c * ‖x‖ ^ 2)
    (ha : ∀ i, DifferentiableOn ℂ (a i) U) (hcont : ∀ᶠ N in l, ContinuousOn (h N) S)
    (hexp : ∀ n : ℕ, ∃ C : ℝ, ∀ᶠ N in l, ∀ x ∈ S,
      ‖h N x - lev N * f (z₀ + realVec x) -
        ∑ i ∈ range (n + 1), a i (z₀ + realVec x) / (lev N : ℂ) ^ i‖ ≤ C / lev N ^ (n + 1)) :
    ∃ γ : ℕ → ℂ,
      γ 0 = Complex.exp (a 0 z₀) * ∫ u : ι → ℝ, Complex.exp (saddleForm f z₀ (realVec u)) ∧
      ∀ n : ℕ, (fun N => ((Real.sqrt (lev N) ^ Fintype.card ι : ℝ) : ℂ) *
            (∫ x in S, Complex.exp (h N x - lev N * f z₀)) -
          ∑ i ∈ range (n + 1), γ i / (lev N : ℂ) ^ i)
        =O[l] fun N => (lev N ^ (n + 1))⁻¹ := by
  have h0S : (0 : ι → ℝ) ∈ S := mem_of_mem_nhds hS0
  have hz₀ : z₀ ∈ U := by
    have := hSU 0 h0S
    rwa [show realVec (0 : ι → ℝ) = 0 from funext fun i => by simp [realVec], add_zero] at this
  obtain ⟨σ, hσ, hσS⟩ := Metric.mem_nhds_iff.1 hS0
  obtain ⟨ρ', hρ', hρU⟩ := Metric.isOpen_iff.1 hU z₀ hz₀
  set ρ := ρ' / 2 with hρdef
  have hρ : 0 < ρ := half_pos hρ'
  have hball : closedBall z₀ ρ ⊆ U :=
    (closedBall_subset_ball (half_lt_self hρ')).trans hρU
  obtain ⟨m, hm⟩ := (isCompact_closedBall z₀ ρ).exists_bound_of_continuousOn
    ((hf.continuousOn.mono hball).sub (continuousOn_const (c := f z₀)))
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm z₀ (mem_closedBall_self hρ.le))
  have hA : ∀ i, ∃ A : ℝ, 0 ≤ A ∧ (∀ z ∈ closedBall z₀ ρ, ‖a i z‖ ≤ A) ∧
      ∀ x ∈ S, ‖a i (z₀ + realVec x)‖ ≤ A := fun i => by
    obtain ⟨A₁, hA₁⟩ := (isCompact_closedBall z₀ ρ).exists_bound_of_continuousOn
      ((ha i).continuousOn.mono hball)
    obtain ⟨A₂, hA₂⟩ := hS.exists_bound_of_continuousOn ((ha i).continuousOn.comp
      (continuous_const.add continuous_realVec).continuousOn hSU)
    exact ⟨max (max A₁ A₂) 0, le_max_right _ _,
      fun z hz => (hA₁ z hz).trans ((le_max_left _ _).trans (le_max_left _ _)),
      fun x hx => (hA₂ x hx).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  choose A hA0 hA1 hA2 using hA
  set κ := max 1 (max (2 / ρ) (1 / σ)) with hκ
  have hκ1 : 1 ≤ κ := le_max_left _ _
  set D : (ι → ℝ) → ℝ := fun u => κ * (1 + ‖u‖) ^ 3 with hD
  have hD1 : ∀ u, 1 ≤ D u := fun u =>
    one_le_mul_of_one_le_of_one_le hκ1 (one_le_pow₀ (by linarith [norm_nonneg u]))
  have hDc : Continuous D := by fun_prop
  have hD2 : ∀ u, (2 / ρ) * (1 + ‖u‖) ≤ D u ∧ (1 / σ) * (1 + ‖u‖) ≤ D u := fun u => by
    have h1 : 1 + ‖u‖ ≤ (1 + ‖u‖) ^ 3 :=
      le_self_pow₀ (by linarith [norm_nonneg u]) (by norm_num)
    exact ⟨mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) h1 (by positivity)
        (by positivity),
      mul_le_mul ((le_max_right _ _).trans (le_max_right _ _)) h1 (by positivity) (by positivity)⟩
  have hin : ∀ (u : ι → ℝ) (t : ℂ), ‖t‖ * (1 + ‖u‖) ≤ ρ → z₀ + t • realVec u ∈ closedBall z₀ ρ :=
    fun u t ht => by
      rw [mem_closedBall, dist_self_add_left, norm_smul, norm_realVec]
      nlinarith [norm_nonneg t]
  have hsmall : ∀ (u : ι → ℝ) (t : ℂ), ‖t‖ ≤ (D u)⁻¹ → ‖t‖ * (1 + ‖u‖) ≤ ρ / 2 ∧ ‖t‖ ≤ 1 :=
    fun u t ht => by
      have hpos : 0 < D u := one_pos.trans_le (hD1 u)
      rw [← one_div, le_div_iff₀ hpos] at ht
      have h2 := mul_le_mul_of_nonneg_left (hD2 u).1 (norm_nonneg t)
      refine ⟨?_, (le_mul_of_one_le_right (norm_nonneg t) (hD1 u)).trans ht⟩
      have : ‖t‖ * (2 / ρ * (1 + ‖u‖)) ≤ 1 := h2.trans ht
      field_simp at this
      linarith
  have hV : ∀ u : ι → ℝ, IsOpen {s : ℂ | z₀ + s • realVec u ∈ U} := fun u =>
    hU.preimage (by fun_prop)
  have hline : ∀ u : ι → ℝ, DifferentiableOn ℂ (fun s : ℂ => f (z₀ + s • realVec u))
      {s : ℂ | z₀ + s • realVec u ∈ U} := fun u =>
    hf.comp (f := fun s : ℂ => z₀ + s • realVec u) (by fun_prop) fun s hs => hs
  -- the quadratic bound at `t = 0`
  have hq0 : ∀ u : ι → ℝ,
      (dslope (dslope (fun s : ℂ => f (z₀ + s • realVec u)) 0) 0 0).re ≤
        -(c * ‖u‖ ^ 2) := fun u => by
    have hd : DifferentiableAt ℂ (dslope (dslope (fun s : ℂ => f (z₀ + s • realVec u)) 0) 0) 0 :=
      (differentiableOn_dslope_dslope ((hV u).mem_nhds (by simpa using hz₀))
        (hline u)).differentiableAt ((hV u).mem_nhds (by simpa using hz₀))
    have ht : Tendsto (fun r : ℝ =>
        (dslope (dslope (fun s : ℂ => f (z₀ + s • realVec u)) 0) 0 (r : ℂ)).re) (𝓝[≠] 0)
        (𝓝 (dslope (dslope (fun s : ℂ => f (z₀ + s • realVec u)) 0) 0 0).re) :=
      ((Complex.continuous_re.tendsto _).comp (hd.continuousAt.tendsto.comp
        (Complex.continuous_ofReal.tendsto' (0 : ℝ) (0 : ℂ) Complex.ofReal_zero))).mono_left
        nhdsWithin_le_nhds
    refine le_of_tendsto ht ?_
    have hev : ∀ᶠ r : ℝ in 𝓝[≠] 0, r • u ∈ S :=
      nhdsWithin_le_nhds ((continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ u) hS0)
    filter_upwards [hev, self_mem_nhdsWithin] with r hr hr0
    have := hmax _ hr
    rw [realVec_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at this
    rw [rescaled_line_of_ne hU hz₀ hf hcrit _ (Complex.ofReal_ne_zero.2 hr0), ← Complex.ofReal_pow,
      Complex.div_ofReal_re, Complex.sub_re, div_le_iff₀ (sq_pos_of_ne_zero hr0)]
    linarith
  have hmain : ∀ n : ℕ, ∃ γ : ℕ → ℂ,
      γ 0 = Complex.exp (a 0 z₀) * ∫ u : ι → ℝ, Complex.exp (saddleForm f z₀ (realVec u)) ∧
      (fun N => ((Real.sqrt (lev N) ^ Fintype.card ι : ℝ) : ℂ) *
            (∫ x in S, Complex.exp (h N x - lev N * f z₀)) -
          ∑ i ∈ range (n + 1), γ i * ((lev N : ℂ)⁻¹) ^ i)
        =O[l] fun N => ((lev N : ℂ)⁻¹) ^ (n + 1) := by
    intro n
    obtain ⟨C, hC⟩ := hexp n
    set F := rescaled f a z₀ n
    set E := 2 * m / ρ ^ 3 + ∑ i ∈ range (n + 1), A i + 1 with hE
    set b : (ι → ℝ) → ℝ := fun u => Real.exp E * Real.exp (-(c * ‖u‖ ^ 2)) with hbdef
    have hint : ∀ j : ℕ, Integrable fun u => b u * D u ^ j := fun j => by
      have := ((integrable_gaussian_mul_pow (ι := ι) hc (3 * j)).const_mul (Real.exp E * κ ^ j))
      simpa only [hbdef, hD, mul_pow, ← pow_mul, mul_comm, mul_assoc, mul_left_comm] using this
    have hsumA : ∀ (t : ℂ) (g : ℕ → ℂ), ‖t‖ ≤ 1 → (∀ i, ‖g i‖ ≤ A i) →
        ‖∑ i ∈ range (n + 1), g i * t ^ (2 * i)‖ ≤ ∑ i ∈ range (n + 1), A i := fun t g ht hg => by
      refine norm_sum_le_of_le _ fun i _ => ?_
      rw [norm_mul, norm_pow]
      exact (mul_le_mul (hg i) (pow_le_one₀ (norm_nonneg t) ht) (by positivity) (hA0 i)).trans_eq
        (mul_one _)
    have hbound : ∀ u t, ‖t‖ ≤ (D u)⁻¹ → ‖F t u‖ ≤ b u := fun u t ht => by
      obtain ⟨h1, h1'⟩ := hsmall u t ht
      have hu : 0 < 1 + ‖u‖ := by positivity
      have hR : 0 < ρ / (1 + ‖u‖) := by positivity
      have hsub : closedBall (0 : ℂ) (ρ / (1 + ‖u‖)) ⊆ {s : ℂ | z₀ + s • realVec u ∈ U} :=
        fun s hs => hball (hin u s (by
          rwa [mem_closedBall_zero_iff, le_div_iff₀ hu] at hs))
      have hsch := norm_dslope_dslope_sub_le hR (hV u) hsub (hline u)
        (deriv_line_eq_zero hU hz₀ hf hcrit _)
        (m := m) (fun s hs => by
          simpa using hm _ (hin u s (by rwa [mem_closedBall_zero_iff, le_div_iff₀ hu] at hs)))
        (t := t) (by rw [le_div_iff₀ hu]; linarith)
      have hq : 2 * m / (ρ / (1 + ‖u‖)) ^ 3 * ‖t‖ ≤ 2 * m / ρ ^ 3 := by
        rw [div_pow, div_div_eq_mul_div, div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hDu : ‖t‖ * (1 + ‖u‖) ^ 3 ≤ 1 := by
          have ht1 : ‖t‖ * D u ≤ 1 := by
            rwa [← le_div_iff₀ (one_pos.trans_le (hD1 u)), one_div]
          exact (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hκ1)
            (norm_nonneg t)).trans ht1
        calc 2 * m * (1 + ‖u‖) ^ 3 * ‖t‖ = 2 * m * (‖t‖ * (1 + ‖u‖) ^ 3) := by ring
          _ ≤ 2 * m * 1 := mul_le_mul_of_nonneg_left hDu (by positivity)
          _ = 2 * m := mul_one _
      have hs := hsumA t (fun i => a i (z₀ + t • realVec u)) h1'
        fun i => hA1 i _ (hin u t (by linarith))
      have hre := (Complex.re_le_norm _).trans (hsch.trans hq)
      rw [Complex.sub_re] at hre
      simp only [F, rescaled, hbdef, Complex.norm_exp, Complex.add_re, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      linarith [hq0 u, (Complex.re_le_norm _).trans hs]
    have hdiff : ∀ u, DiffContOnCl ℂ (F · u) (ball 0 (D u)⁻¹) := fun u => by
      refine DifferentiableOn.diffContOnCl (DifferentiableOn.mono
        (t := {s : ℂ | z₀ + s • realVec u ∈ U})
        ?_ ?_)
      · refine DifferentiableOn.cexp (.add (differentiableOn_dslope_dslope
          ((hV u).mem_nhds (by simpa using hz₀)) (hline u))
          (DifferentiableOn.fun_sum fun i _ => ?_))
        exact ((ha i).comp (f := fun s : ℂ => z₀ + s • realVec u) (by fun_prop) fun s hs => hs).mul
          (by fun_prop)
      · refine closure_ball_subset_closedBall.trans fun s hs => hball (hin u s ?_)
        linarith [(hsmall u s (mem_closedBall_zero_iff.1 hs)).1]
    have hFc : ∀ t, t ≠ 0 → ContinuousOn (F t) {u | ‖t‖ * D u ≤ 1 / 2} := fun t ht0 => by
      have hmem : ∀ u ∈ {u | ‖t‖ * D u ≤ 1 / 2}, z₀ + t • realVec u ∈ U := fun u hu => by
        refine hball (hin u t ?_)
        have := (hsmall u t ?_).1
        · linarith
        · rw [← one_div, le_div_iff₀ (one_pos.trans_le (hD1 u))]
          exact le_trans hu (by norm_num)
      have hz : Continuous fun u : ι → ℝ => z₀ + t • realVec u :=
        continuous_const.add (continuous_realVec.const_smul t)
      have hasum : ContinuousOn (fun u : ι → ℝ =>
          ∑ i ∈ range (n + 1), a i (z₀ + t • realVec u) * t ^ (2 * i)) {u | ‖t‖ * D u ≤ 1 / 2} :=
        continuousOn_finsetSum _ fun i _ =>
          ((ha i).continuousOn.comp hz.continuousOn hmem).mul continuousOn_const
      refine ContinuousOn.cexp (ContinuousOn.add ?_ hasum)
      simp only [rescaled_line_of_ne hU hz₀ hf hcrit _ ht0]
      exact ((hf.continuousOn.comp hz.continuousOn hmem).sub continuousOn_const).div_const _
    set M := 2 * n + 2 with hM
    set Γ : ℕ → ℂ := fun k => ∫ u, taylorCoeff F k u
    have hodd : ∀ i : ℕ, Γ (2 * i + 1) = 0 := fun i => by
      have h1 := integral_neg_eq_self (fun u => taylorCoeff F (2 * i + 1) u)
        (volume : Measure (ι → ℝ))
      simp only [F, taylorCoeff_rescaled_neg hU hz₀ hf hcrit, (odd_two_mul_add_one i).neg_one_pow,
        neg_one_mul, integral_neg] at h1
      simpa [Γ, F, neg_eq_iff_add_eq_zero, ← two_mul] using h1
    refine ⟨fun i => Γ (2 * i), ?_, ?_⟩
    · simp only [Γ, mul_zero, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only [taylorCoeff, iteratedDeriv_zero, F, rescaled, Nat.factorial_zero, Nat.cast_one,
        inv_one, one_mul, zero_smul, add_zero, sum_range_succ' _ n, mul_zero, pow_zero, mul_one]
      rw [dslope_dslope_self (hV u) (by simpa using hz₀) (hline u), add_comm, Complex.exp_add,
        ← saddleForm]
      simp
    refine IsBigO.of_bound ((2 * max C 0 + M + 2) * 2 ^ M * ∫ u, b u * D u ^ M) ?_
    have hCsmall : ∀ᶠ N in l, max C 0 / lev N ^ (n + 1) ≤ 1 :=
      ((tendsto_const_nhds (x := max C 0)).div_atTop
        ((tendsto_pow_atTop n.succ_ne_zero).comp hlev)).eventually_le_const
        one_pos
    filter_upwards [hC, hcont, hlev.eventually_ge_atTop 1, hCsmall] with N hN hNc hN1 hNsmall
    have hN0 : 0 < lev N := lt_of_lt_of_le one_pos hN1
    set ε := (Real.sqrt (lev N))⁻¹ with hεdef
    have hε : 0 < ε := inv_pos.2 (Real.sqrt_pos.2 hN0)
    have hε1 : ε ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hN1)
    have hεN : ε ^ 2 = (lev N)⁻¹ := by rw [inv_pow, Real.sq_sqrt hN0.le]
    have hεNC : (ε : ℂ) ^ 2 = (lev N : ℂ)⁻¹ := by rw [← Complex.ofReal_pow, hεN]; push_cast; rfl
    set G : (ι → ℝ) → ℂ := fun u =>
      S.indicator (fun x => Complex.exp (h N x - lev N * f z₀)) (ε • u)
    have hGint : ∫ u, G u = ((Real.sqrt (lev N) ^ Fintype.card ι : ℝ) : ℂ) *
        ∫ x in S, Complex.exp (h N x - lev N * f z₀) := by
      rw [Measure.integral_comp_smul volume
          (S.indicator fun x => Complex.exp (h N x - lev N * f z₀)),
        integral_indicator hS.measurableSet, Module.finrank_pi,
        show (ε ^ Fintype.card ι)⁻¹ = Real.sqrt (lev N) ^ Fintype.card ι by
          rw [hεdef, inv_pow, inv_inv],
        abs_of_nonneg (by positivity), Complex.real_smul]
    have hpow : ∀ i, ((lev N : ℂ)⁻¹) ^ i = (ε : ℂ) ^ (2 * i) := fun i => by rw [pow_mul, hεNC]
    have hNE : ∀ x ∈ S, ∃ e : ℂ, ‖e‖ ≤ max C 0 * ε ^ M ∧ h N x - lev N * f z₀ =
        lev N * (f (z₀ + realVec x) - f z₀) +
          ∑ i ∈ range (n + 1), a i (z₀ + realVec x) * (ε : ℂ) ^ (2 * i) + e := fun x hx => by
      refine ⟨_, ?_, eq_add_of_sub_eq' rfl⟩
      rw [hM, show 2 * n + 2 = 2 * (n + 1) by ring, pow_mul, hεN, inv_pow, ← div_eq_mul_inv]
      refine le_trans (le_of_eq ?_) ((hN x hx).trans
        (div_le_div_of_nonneg_right (le_max_left C 0) (by positivity)))
      congr 1
      rw [show ∑ i ∈ range (n + 1), a i (z₀ + realVec x) / (lev N : ℂ) ^ i =
          ∑ i ∈ range (n + 1), a i (z₀ + realVec x) * (ε : ℂ) ^ (2 * i) from
        sum_congr rfl fun i _ => by rw [← hpow, inv_pow, div_eq_mul_inv]]
      ring
    have hεM : max C 0 * ε ^ M ≤ 1 := by
      rwa [hM, show 2 * n + 2 = 2 * (n + 1) by ring, pow_mul, hεN, inv_pow, ← div_eq_mul_inv]
    have hnorm : ‖(ε : ℂ)‖ = ε := Complex.norm_of_nonneg hε.le
    have hGb : ∀ u, ‖G u‖ ≤ b u := fun u => by
      by_cases hu : ε • u ∈ S
      · obtain ⟨e, he, hh⟩ := hNE _ hu
        simp only [G, Set.indicator_of_mem hu, hh, Complex.norm_exp, hbdef, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h1 := hmax _ hu
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hεN] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 hN0.le
        rw [show lev N * ((f z₀).re - c * ((lev N)⁻¹ * ‖u‖ ^ 2)) =
          lev N * (f z₀).re - c * ‖u‖ ^ 2 by field_simp] at h2
        have hs := hsumA ε (fun i => a i (z₀ + realVec (ε • u))) (by rwa [hnorm])
          fun i => hA2 i _ hu
        simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, hE]
        linarith [(Complex.re_le_norm _).trans hs, (Complex.re_le_norm e).trans (he.trans hεM),
          (by positivity : 0 ≤ 2 * m / ρ ^ 3)]
      · simp only [G, Set.indicator_of_notMem hu, norm_zero]
        exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    have hGF : ∀ u, ‖(ε : ℂ)‖ * D u ≤ 1 / 2 →
        ‖G u - F ε u‖ ≤ 2 * max C 0 * (b u * (‖(ε : ℂ)‖ * D u) ^ M) := fun u hu => by
      rw [hnorm] at hu ⊢
      have hεu : ε • u ∈ S := hσS (by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
        have := le_trans (mul_le_mul_of_nonneg_left (hD2 u).2 hε.le) hu
        field_simp at this
        nlinarith [norm_nonneg u])
      obtain ⟨e, he, hh⟩ := hNE _ hεu
      have hFb : ‖F ε u‖ ≤ b u := hbound u ε (by
        rw [hnorm, ← one_div, le_div_iff₀ (one_pos.trans_le (hD1 u))]
        linarith)
      have hGe : G u = F ε u * Complex.exp e := by
        simp only [G, Set.indicator_of_mem hεu, hh, F, rescaled, ← Complex.exp_add,
          rescaled_line_of_ne hU hz₀ hf hcrit _ (Complex.ofReal_ne_zero.2 hε.ne'), hεNC,
          realVec_smul]
        congr 1
        field_simp
      rw [hGe, show F ε u * Complex.exp e - F ε u = F ε u * (Complex.exp e - 1) by ring, norm_mul]
      refine (mul_le_mul hFb (Complex.norm_exp_sub_one_le (he.trans hεM)) (norm_nonneg _)
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).trans ?_
      rw [mul_pow]
      calc b u * (2 * ‖e‖) ≤ b u * (2 * (max C 0 * (ε ^ M * D u ^ M))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (he.trans ?_) zero_le_two)
              (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
            exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity)
              (one_le_pow₀ (hD1 u))) (le_max_right _ _)
        _ = _ := by ring
    have hGm : AEStronglyMeasurable G volume :=
      ((aestronglyMeasurable_indicator_iff (hS.measurableSet.preimage (measurable_const_smul ε))).2
        ((ContinuousOn.cexp ((hNc.sub continuousOn_const).comp
          (continuous_const_smul ε).continuousOn fun u hu => hu)).aestronglyMeasurable
          (hS.measurableSet.preimage (measurable_const_smul ε)))).congr
        (Eventually.of_forall fun u => (Set.indicator_comp_right (fun x : ι → ℝ => ε • x)
          (g := fun x => Complex.exp (h N x - lev N * f z₀))))
    have key := norm_integral_sub_sum_le hD1 hDc hdiff hbound hFc hint (t := (ε : ℂ)) (M := M)
      (C := 2 * max C 0) (by positivity) hGm hGb hGF
    have heven : ∀ j, ∑ k ∈ range (2 * j), Γ k * (ε : ℂ) ^ k =
        ∑ i ∈ range j, Γ (2 * i) * ((lev N : ℂ)⁻¹) ^ i := fun j => by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, sum_range_succ, sum_range_succ,
          sum_range_succ,
          ih, hodd, zero_mul, add_zero, ← hpow]
    rw [hGint, hnorm, hM, show 2 * n + 2 = 2 * (n + 1) by ring, heven] at key
    refine key.trans (le_of_eq ?_)
    rw [hM, show 2 * n + 2 = 2 * (n + 1) by ring, pow_mul ε, hεN, norm_pow, norm_inv,
      Complex.norm_of_nonneg hN0.le]
  have hε : Tendsto (fun N => (lev N : ℂ)⁻¹) l (𝓝 0) := by
    simpa [Function.comp_def] using
      (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).comp
        (tendsto_inv_atTop_zero.comp hlev)
  have hne : ∀ᶠ N in l, (lev N : ℂ)⁻¹ ≠ 0 :=
    (hlev.eventually_gt_atTop 0).mono fun N hN => inv_ne_zero (Complex.ofReal_ne_zero.2 hN.ne')
  set u : τ → ℂ := fun N => ((Real.sqrt (lev N) ^ Fintype.card ι : ℝ) : ℂ) *
    ∫ x in S, Complex.exp (h N x - lev N * f z₀)
  have hsucc : ∀ n : ℕ, ∃ γ : ℕ → ℂ,
      (fun N => u N - ∑ i ∈ range n, γ i * ((lev N : ℂ)⁻¹) ^ i) =O[l]
        fun N => ((lev N : ℂ)⁻¹) ^ n := by
    intro n
    obtain ⟨γ, -, hγ⟩ := hmain n
    have h1 : (fun N => ((lev N : ℂ)⁻¹) ^ (n + 1)) =O[l] fun N => ((lev N : ℂ)⁻¹) ^ n := by
      simpa [pow_succ'] using
        ((hε.isBigO_one ℂ).mul (isBigO_refl (fun N => ((lev N : ℂ)⁻¹) ^ n) l))
    exact ⟨γ, ((hγ.trans h1).add
      ((isBigO_refl (fun N => ((lev N : ℂ)⁻¹) ^ n) l).const_mul_left (γ n))).congr_left
      fun N => by rw [sum_range_succ]; ring⟩
  obtain ⟨γ, hγ⟩ := exists_coeff_of_forall_order hε hne hsucc
  refine ⟨γ, ?_, fun n => IsBigO.of_norm_right (((hγ (n + 1)).norm_right.congr
    (fun N => ?_) fun N => ?_))⟩
  · obtain ⟨γ', h0, hγ'⟩ := hmain 0
    rw [← h0]
    refine sub_eq_zero.1 (eq_zero_of_sum_isBigO hε hne (n := 1) (c := fun i => γ i - γ' i) ?_ 0
      one_pos)
    exact (hγ'.sub (hγ 1)).congr_left fun N => by simp [u]
  · simp only [u, inv_pow, div_eq_mul_inv]
  · simp

variable {h : ℕ → (ι → ℝ) → ℂ}

/-- **The saddle point method to all orders.** -/
theorem exists_saddle_expansion (hU : IsOpen U) (hS : IsCompact S) (hS0 : S ∈ 𝓝 0)
    (hSU : ∀ x ∈ S, z₀ + realVec x ∈ U) (hf : DifferentiableOn ℂ f U)
    (hcrit : fderiv ℂ f z₀ = 0) (hc : 0 < c)
    (hmax : ∀ x ∈ S, (f (z₀ + realVec x)).re ≤ (f z₀).re - c * ‖x‖ ^ 2)
    (ha : ∀ i, DifferentiableOn ℂ (a i) U) (hcont : ∀ᶠ N in atTop, ContinuousOn (h N) S)
    (hexp : ∀ n : ℕ, ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ x ∈ S,
      ‖h N x - N * f (z₀ + realVec x) -
        ∑ i ∈ range (n + 1), a i (z₀ + realVec x) / (N : ℂ) ^ i‖ ≤ C / (N : ℝ) ^ (n + 1)) :
    ∃ γ : ℕ → ℂ,
      γ 0 = Complex.exp (a 0 z₀) * ∫ u : ι → ℝ, Complex.exp (saddleForm f z₀ (realVec u)) ∧
      ∀ n : ℕ, (fun N : ℕ => ((Real.sqrt N ^ Fintype.card ι : ℝ) : ℂ) *
            (∫ x in S, Complex.exp (h N x - N * f z₀)) -
          ∑ i ∈ range (n + 1), γ i / (N : ℂ) ^ i)
        =O[atTop] fun N : ℕ => ((N : ℝ) ^ (n + 1))⁻¹ := by
  obtain ⟨γ, hγ0, hγ⟩ := exists_saddle_expansion_of_tendsto (lev := fun N : ℕ => (N : ℝ)) (h := h)
    tendsto_natCast_atTop_atTop hU hS hS0 hSU hf hcrit hc hmax ha hcont
    (by simpa only [Complex.ofReal_natCast] using hexp)
  exact ⟨γ, hγ0, by simpa only [Complex.ofReal_natCast] using hγ⟩

end VolumeConjecture.Expansion

end
