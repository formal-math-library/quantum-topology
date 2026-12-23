import Canon.Lemmas.VolumeConjecture.OddRootFactorial
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Factor
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Potential
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.SineProduct

/-!
# The continuation of the factor to a collar of the square

For `-π/8 < Re z < π/2 + π/8` about `r/8` steps of the difference equation carry the factor into
the strip, so it continues holomorphically across `0`, where it vanishes at the lattice points.
The translate by `π` of a lattice point meets the continuation exactly, up to the factor `± 2`,
and the modulus of the continuation is bounded by `exp (r/4π envelope)`, uniformly.

## Main definitions

* `WRT.FigureEightAsymptotics.factorExt`: the continued factor.

## Main results

* `WRT.FigureEightAsymptotics.factorExt_eq_factor`: it agrees with the factor on the overlap.
* `WRT.FigureEightAsymptotics.factorExt_translate`: its values at the translated lattice points.
* `WRT.FigureEightAsymptotics.eventually_norm_factorExt_le`: the bound by the envelope.
* `WRT.FigureEightAsymptotics.eventually_abs_inv_sineProduct_le`: the bound of the real terms.
-/

noncomputable section

open Complex Finset Filter Set Canon.QuantumDilog VolumeConjecture.Expansion
open scoped Real Topology

namespace WRT.FigureEightAsymptotics

/-- The number of steps by which `factorExt` reaches into the strip: about an eighth of `r`. -/
def collarSteps (r : ℕ) : ℕ := r / 8 + 1

/-- The factor continued to the collar `-π/8 < Re z < π/2 + π/8` by its difference equation. -/
def factorExt (r : ℕ) (z : ℂ) : ℂ :=
  (∏ j ∈ range (collarSteps r), 2 * Complex.sin (z + (2 * j + 1) * π / r)) *
    factor r (z + 2 * π * collarSteps r / r)

/-- The collar. -/
def collar : Set ℂ := {z : ℂ | -(π / 8) < z.re ∧ z.re < π / 2 + π / 8}

/-- The number of steps is just above `r/8`. -/
theorem collarSteps_bounds (r : ℕ) :
    (r : ℝ) < 8 * collarSteps r ∧ 8 * (collarSteps r : ℝ) ≤ r + 8 := by
  have h1 : r < 8 * collarSteps r := by unfold collarSteps; omega
  have h2 : 8 * collarSteps r ≤ r + 8 := by unfold collarSteps; omega
  constructor
  · exact_mod_cast h1
  · exact_mod_cast h2

/-- The real part after `n` steps of `2π/r`. -/
theorem re_add_two_pi_mul_div (z : ℂ) (n r : ℕ) :
    (z + 2 * π * (n : ℂ) / r).re = z.re + 2 * π * n / r := by
  rw [show (2 * π * (n : ℂ) / r) = ((2 * π * n / r : ℝ) : ℂ) by push_cast; rfl]
  simp

/-- The shifted collar lies in the strip. -/
theorem collarSteps_mem {r : ℕ} (hr : 32 ≤ r) {z : ℂ} (hz : z ∈ collar) :
    0 < (z + 2 * π * collarSteps r / r).re ∧ (z + 2 * π * collarSteps r / r).re < π := by
  obtain ⟨h1, h2⟩ := collarSteps_bounds r
  have hr' : (32 : ℝ) ≤ r := by exact_mod_cast hr
  have hlo : π / 4 < 2 * π * collarSteps r / r := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
    nlinarith [Real.pi_pos]
  have hhi : 2 * π * collarSteps r / r ≤ π / 4 + π / 16 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [Real.pi_pos]
  rw [re_add_two_pi_mul_div]
  constructor <;> linarith [hz.1, hz.2, Real.pi_pos]

/-- The continued factor is holomorphic on the collar. -/
theorem differentiableOn_factorExt {r : ℕ} (hr : 32 ≤ r) :
    DifferentiableOn ℂ (factorExt r) collar := by
  refine DifferentiableOn.mul ?_ ((differentiableOn_factor (by omega)).comp
    ((differentiable_id.add_const _).differentiableOn) fun z hz => collarSteps_mem hr hz)
  exact (Differentiable.fun_finsetProd fun j _ => by fun_prop).differentiableOn

/-- Steps of the difference equation inside the strip. -/
theorem factor_eq_prod_mul {r n : ℕ} (hr : 2 ≤ r) {z : ℂ} (h0 : 0 < z.re)
    (h1 : z.re + 2 * π * n / r < π) :
    factor r z =
      (∏ j ∈ range n, 2 * Complex.sin (z + (2 * j + 1) * π / r)) *
        factor r (z + 2 * π * n / r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have hstep : 2 * π * (n : ℝ) / r + 2 * π / r = 2 * π * ((n + 1 : ℕ) : ℝ) / r := by
      push_cast; ring
    have hp : 0 < π / r := by positivity
    have hn0 : 0 ≤ 2 * π * (n : ℝ) / r := by positivity
    have h2 : π / r + π / r = 2 * π / r := by ring
    have hre : (z + (2 * (n : ℂ) + 1) * π / r).re = z.re + 2 * π * n / r + π / r := by
      rw [show (2 * (n : ℂ) + 1) * π / r = ((2 * π * n / r + π / r : ℝ) : ℂ) by push_cast; ring]
      simp [add_assoc]
    have hs := factor_sub hr (α := z + (2 * (n : ℂ) + 1) * π / r) (by rw [hre]; linarith)
      (by rw [hre]; linarith)
    rw [show z + (2 * (n : ℂ) + 1) * π / r - π / r = z + 2 * π * n / r by ring,
      show z + (2 * (n : ℂ) + 1) * π / r + π / r = z + 2 * π * ((n + 1 : ℕ) : ℂ) / r by
        push_cast; ring] at hs
    rw [ih (by linarith), hs, prod_range_succ]
    ring

/-- Every number of steps landing in the strip gives the continued factor. -/
theorem factorExt_eq_prod_mul {r n : ℕ} (hr : 32 ≤ r) {z : ℂ} (hz : z ∈ collar)
    (h0 : 0 < z.re + 2 * π * n / r) (h1 : z.re + 2 * π * n / r < π) :
    factorExt r z =
      (∏ j ∈ range n, 2 * Complex.sin (z + (2 * j + 1) * π / r)) *
        factor r (z + 2 * π * n / r) := by
  have key : ∀ n k : ℕ, 0 < z.re + 2 * π * n / r → z.re + 2 * π * (n + k : ℕ) / r < π →
      (∏ j ∈ range n, 2 * Complex.sin (z + (2 * j + 1) * π / r)) *
          factor r (z + 2 * π * n / r) =
        (∏ j ∈ range (n + k), 2 * Complex.sin (z + (2 * j + 1) * π / r)) *
          factor r (z + 2 * π * (n + k : ℕ) / r) := fun n k h0 h1 => by
    rw [factor_eq_prod_mul (n := k) (by omega) (z := z + 2 * π * n / r)
      (by rw [re_add_two_pi_mul_div]; exact h0)
      (by rw [re_add_two_pi_mul_div]; exact lt_of_eq_of_lt (by push_cast; ring) h1),
      prod_range_add, ← mul_assoc]
    congr 1
    · refine congrArg _ (prod_congr rfl fun j _ => ?_)
      push_cast
      ring_nf
    · push_cast
      ring_nf
  obtain ⟨hM0, hM1⟩ := collarSteps_mem hr hz
  rw [re_add_two_pi_mul_div] at hM0 hM1
  rcases le_total n (collarSteps r) with h | h
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
    rw [factorExt, hk, key n k h0 (by rw [← hk]; exact hM1)]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact key _ k hM0 h1

/-- On the overlap the continued factor is the factor. -/
theorem factorExt_eq_factor {r : ℕ} (hr : 32 ≤ r) {z : ℂ} (hz : z ∈ collar) (h0 : 0 < z.re) :
    factorExt r z = factor r z := by
  simpa using factorExt_eq_prod_mul (n := 0) hr hz (by simpa using h0)
    (by simp; linarith [hz.2, Real.pi_pos])

/-- The continued factor vanishes at the lattice points just left of the origin. -/
theorem factorExt_eq_zero {r j : ℕ} (hj : j < collarSteps r) :
    factorExt r (-((2 * j + 1) * π / r)) = 0 := by
  rw [factorExt, prod_eq_zero (mem_range.2 hj) (by simp), zero_mul]

/-- The translate by `π`: at `π (2a+1)/r - π` the continued factor is `± 2 / Q a`. -/
theorem factorExt_translate {m a : ℕ} (ha : m < a + collarSteps (2 * m + 1))
    (ha' : a + collarSteps (2 * m + 1) ≤ 2 * m) :
    factorExt (2 * m + 1) (π * (2 * (a : ℂ) + 1) / (2 * m + 1 : ℕ) - π) =
      2 * (-1) ^ (m + a) / (sineProduct (2 * m + 1) a : ℂ) := by
  set r := 2 * m + 1 with hr
  set M := collarSteps r
  set b := 2 * m - (a + M) with hb
  have hodd : Odd r := ⟨m, hr⟩
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hQb : (sineProduct r b : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (sineProduct_ne_zero hodd (by omega))
  have harg : (π : ℂ) * (2 * (a : ℂ) + 1) / r - π + 2 * π * M / r =
      π - π * (2 * (b : ℂ) + 1) / r := by
    rw [hb, Nat.cast_sub ha']
    field_simp
    rw [hr]
    push_cast
    ring
  have hbre : 0 < (π * (2 * (b : ℂ) + 1) / r).re ∧ (π * (2 * (b : ℂ) + 1) / r).re < π := by
    rw [show (π : ℂ) * (2 * (b : ℂ) + 1) / r = ((π * (2 * b + 1) / r : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
    refine ⟨by positivity, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    refine mul_lt_mul_of_pos_left ?_ Real.pi_pos
    exact_mod_cast (show 2 * b + 1 < r by omega)
  have hf := factor_mul_factor_pi_sub (r := r) (by omega) hbre.1 hbre.2
  rw [factor_lattice (by omega), ofReal_inv, inv_mul_eq_iff_eq_mul₀ hQb] at hf
  have hprod : ∀ n : ℕ, n + a ≤ 2 * m →
      (∏ j ∈ range n, 2 * Complex.sin (π * (2 * (a : ℂ) + 1) / r - π + (2 * j + 1) * π / r)) *
        sineProduct r a = (-1) ^ n * sineProduct r (a + n) := fun n hn => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [prod_range_succ, mul_right_comm, ih (by omega), ← add_assoc a n 1, sineProduct_succ,
        show (π : ℂ) * (2 * (a : ℂ) + 1) / r - π + (2 * n + 1) * π / r =
          ((2 * π * ((a + n : ℕ) + 1) / r : ℝ) : ℂ) - π by push_cast; ring, Complex.sin_sub_pi]
      push_cast
      ring
  have h2 := sineProduct_mul_sineProduct_sub (m := m) (n := b) (by omega)
  rw [show 2 * m - b = a + M by omega] at h2
  have hQa : (sineProduct r a : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (sineProduct_ne_zero hodd (by omega))
  rw [factorExt, harg, hf, eq_div_iff hQa, mul_right_comm, hprod M (by omega)]
  have h2' := congrArg ((↑) : ℝ → ℂ) h2
  push_cast at h2'
  have hsign : ((-1 : ℂ)) ^ M * (-1) ^ (m + b) = (-1) ^ (m + a) := by
    rw [← pow_add, neg_one_pow_congr]
    rw [Nat.even_iff, Nat.even_iff]
    omega
  have hr' : (2 * (m : ℂ) + 1) = r := by rw [hr]; push_cast; ring
  rw [hr'] at h2'
  field_simp
  rw [← hsign]
  linear_combination (-1 : ℂ) ^ M * h2'

/-- The modulus of a complex sine. -/
theorem norm_sin_le_sqrt (u s : ℝ) :
    ‖Complex.sin (u + s * I)‖ ≤ Real.sqrt (u ^ 2 + Real.sinh s ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [Complex.sq_norm, normSq_sin_add_mul_I]
  exact add_le_add (sq_le_sq.2 Real.abs_sin_le_abs) le_rfl

/-- The rate of a factor bounds its modulus, uniformly on compact parts of the strip. -/
theorem eventually_norm_factor_le {Z : Set ℂ} (hZ : Z ⊆ {α : ℂ | 0 < α.re ∧ α.re < π})
    (hc : IsCompact Z) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ α ∈ Z,
      ‖factor r α‖ ≤ Real.exp (r / (4 * π) * ((lob α).re + ε)) := by
  set Z' : Set ℂ := insert (1 / 2 : ℂ) ((fun α : ℂ => α / π) '' Z)
  have hZ' : Z' ⊆ {t : ℂ | 0 < t.re ∧ t.re < 1} := by
    rintro t (rfl | ⟨α, hα, rfl⟩)
    · norm_num
    · simp only [mem_ofPred_eq, Complex.div_ofReal_re]
      exact ⟨div_pos (hZ hα).1 Real.pi_pos, (div_lt_one Real.pi_pos).2 (hZ hα).2⟩
  obtain ⟨C, hC⟩ :=
    hasExponentExpansion_levelDilog_half Z' hZ' ((hc.image (by fun_prop)).insert _) 0
  have hlarge : ∀ᶠ r : ℕ in atTop, 2 * |C| ≤ r / (4 * π) * ε :=
    ((tendsto_natCast_atTop_atTop.atTop_div_const (by positivity)).atTop_mul_const hε).eventually
      (eventually_ge_atTop _)
  filter_upwards [hC, hlarge, eventually_ge_atTop 2] with r hr hε' hr2 α hα
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have key : ∀ t ∈ Z', ‖levelDilog ((r : ℝ) / 2) t - r * (dilog t / 2)‖ ≤ |C| := fun t ht => by
    have h := hr t ht
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, div_one, one_mul,
      dilogCoeff_zero, sub_zero, pow_one] at h
    exact h.trans ((div_le_div_of_nonneg_right (le_abs_self C) hr0.le).trans
      (div_le_self (abs_nonneg C) (by exact_mod_cast (by omega : 1 ≤ r))))
  have h1 := key _ (Or.inr ⟨α, hα, rfl⟩)
  have h2 := key _ (Or.inl rfl)
  have e : ∀ A B : ℂ, A - B + I * r * (α - π / 2) ^ 2 / (4 * π) =
      ((r / (4 * π) : ℝ) : ℂ) * lob α +
        ((A - r * (dilog (α / π) / 2)) - (B - r * (dilog (1 / 2) / 2))) := fun A B => by
    rw [lob]
    push_cast
    field_simp
    ring
  have hs : Real.sqrt (2 / r) ≤ 1 := Real.sqrt_le_one.2
    ((div_le_one hr0).2 (by exact_mod_cast hr2))
  rw [factor, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Complex.norm_exp, e]
  refine (mul_le_of_le_one_left (Real.exp_pos _).le hs).trans (Real.exp_le_exp.2 ?_)
  rw [Complex.add_re, Complex.re_ofReal_mul, mul_add]
  refine add_le_add_right ((Complex.re_le_norm _).trans ((norm_sub_le _ _).trans ?_)) _
  linarith

/-- The bound of the rate through the translation to `max |x| σ`. -/
def shiftedEnvelope (σ x s : ℝ) : ℝ :=
  height (max |x| σ) s +
    2 * (max |x| σ - x) * Real.log (2 * Real.sqrt (max |x| σ ^ 2 + Real.sinh s ^ 2))

/-- At `σ = 0` the translated bound is the envelope. -/
theorem shiftedEnvelope_zero (x s : ℝ) : shiftedEnvelope 0 x s = envelope x s := by
  rw [shiftedEnvelope, envelope, max_eq_left (abs_nonneg x), sq_abs]
  rcases le_total 0 x with h | h
  · simp [abs_of_nonneg h, max_eq_right (neg_nonpos.2 h)]
  · rw [abs_of_nonpos h, max_eq_left (neg_nonneg.2 h)]
    ring

/-- For small `σ` the translated bound is uniformly near the envelope. -/
theorem exists_shiftedEnvelope_le {ρ : ℝ} (hρ : ρ < π / 8) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ ∈ Ioo 0 (π / 8), ∀ x ∈ Icc (-ρ) (π / 2 + ρ), ∀ s ∈ Icc (-B) B,
      shiftedEnvelope σ x s ≤ envelope x s + ε := by
  set S : Set (ℝ × ℝ × ℝ) := Icc 0 (π / 8) ×ˢ Icc (-ρ) (π / 2 + ρ) ×ˢ Icc (-B) B with hS
  have hc : ContinuousOn (fun q : ℝ × ℝ × ℝ => shiftedEnvelope q.1 q.2.1 q.2.2) S := by
    simp only [shiftedEnvelope, mul_assoc]
    refine ContinuousOn.add (continuousOn_height.comp
      (f := fun q : ℝ × ℝ × ℝ => (max |q.2.1| q.1, q.2.2)) (by fun_prop) ?_)
      (continuous_const.mul continuous_max_sub_mul_log).continuousOn
    intro q hq
    refine ⟨⟨lt_of_lt_of_le (by linarith [Real.pi_pos])
      ((abs_nonneg q.2.1).trans (le_max_left _ _)), max_lt (abs_lt.2 ⟨?_, ?_⟩) ?_⟩, trivial⟩ <;>
      linarith [Real.pi_pos, hq.1.2, hq.2.1.1, hq.2.1.2]
  obtain ⟨δ, hδ, hδS⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).uniformContinuousOn_of_continuous hc)
    ε hε
  refine ⟨min δ (π / 8) / 2, ⟨by positivity, ?_⟩, fun x hx s hs => ?_⟩
  · linarith [min_le_right δ (π / 8), Real.pi_pos]
  have h := hδS (min δ (π / 8) / 2, x, s) ⟨⟨by positivity, by
    linarith [min_le_right δ (π / 8), Real.pi_pos]⟩, hx, hs⟩ (0, x, s)
    ⟨⟨le_rfl, by positivity⟩, hx, hs⟩ (by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero,
        abs_of_pos (by positivity)]
      linarith [min_le_left δ (π / 8), (by positivity : 0 < min δ (π / 8))])
  simp only [shiftedEnvelope_zero, Real.dist_eq] at h
  linarith [(abs_lt.1 h).2]

/-- **The continued factor is bounded by the envelope**, uniformly over the collar. -/
theorem eventually_norm_factorExt_le {ρ : ℝ} (hρ : ρ < π / 8) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ x ∈ Icc (-ρ) (π / 2 + ρ), ∀ s ∈ Icc (-B) B,
      ‖factorExt r (x + s * I)‖ ≤ Real.exp (r / (4 * π) * (envelope x s + ε)) := by
  obtain ⟨σ, hσ, hσE⟩ := exists_shiftedEnvelope_le hρ B (ε := ε / 4) (by positivity)
  set S : Set (ℝ × ℝ) := Icc σ (3 * π / 4) ×ˢ Icc (-B) B
  set L : ℝ × ℝ → ℝ := fun q => Real.log (2 * Real.sqrt (q.1 ^ 2 + Real.sinh q.2 ^ 2))
  have hpos : ∀ q ∈ S, 0 < 2 * Real.sqrt (q.1 ^ 2 + Real.sinh q.2 ^ 2) := fun q hq => by
    have := hσ.1.trans_le hq.1.1
    positivity
  have hLc : ContinuousOn L S := fun q hq =>
    ((show Continuous fun q : ℝ × ℝ => 2 * Real.sqrt (q.1 ^ 2 + Real.sinh q.2 ^ 2) by
      fun_prop).continuousAt.log (hpos q hq).ne').continuousWithinAt
  obtain ⟨D, hD⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hLc
  have hS : MapsTo (fun q : ℝ × ℝ => (q.1, q.2)) S
      (Ioo (-(π / 2)) (3 * π / 2) ×ˢ Set.univ) := fun q hq =>
    ⟨⟨by linarith [hσ.1, hq.1.1, Real.pi_pos], by linarith [hq.1.2, Real.pi_pos]⟩, trivial⟩
  obtain ⟨δ, hδ, hδS⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (continuousOn_height.comp (f := fun q : ℝ × ℝ => (q.1, q.2)) (by fun_prop) hS))
    (ε / 4) (by positivity)
  have hZ : (fun q : ℝ × ℝ => (q.1 : ℂ) + q.2 * I) '' S ⊆ {α : ℂ | 0 < α.re ∧ α.re < π} := by
    rintro α ⟨q, hq, rfl⟩
    simp
    constructor <;> linarith [hσ.1, hq.1.1, hq.1.2, Real.pi_pos]
  have hsmall : ∀ᶠ r : ℕ in atTop, 2 * π / r < min δ (π / 8) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually_lt_const
      (lt_min hδ (by positivity))
  have hbig : ∀ᶠ r : ℕ in atTop, D + 4 * π / σ ≤ r / (4 * π) * (ε / 4) :=
    ((tendsto_natCast_atTop_atTop.atTop_div_const (by positivity)).atTop_mul_const
      (by positivity)).eventually (eventually_ge_atTop _)
  filter_upwards [eventually_norm_factor_le hZ ((isCompact_Icc.prod isCompact_Icc).image
      (by fun_prop)) (ε := ε / 4) (by positivity),
    hsmall, hbig, eventually_ge_atTop 32] with r hfr hsm hbg hr x hx s hs
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hpi := Real.pi_pos
  have hh : 0 < 2 * π / r := by positivity
  set h := 2 * π / (r : ℝ) with hhdef
  have hh' : h < δ ∧ h < π / 8 := lt_min_iff.1 hsm
  have hz : ((x : ℂ) + s * I) ∈ collar := by
    simp only [collar, mem_ofPred_eq, add_re, ofReal_re, mul_re, I_re, mul_zero, I_im, mul_one,
      ofReal_im, sub_self, add_zero]
    constructor <;> linarith [hx.1, hx.2]
  set X := max |x| σ with hX
  have hXσ : σ ≤ X := le_max_right _ _
  have hXabs : |x| ≤ X := le_max_left _ _
  have hXx : x ≤ X := (le_abs_self x).trans hXabs
  have hXle : X + h ≤ 3 * π / 4 := by
    have : |x| ≤ π / 2 + ρ := abs_le.2 ⟨by linarith [hx.1], hx.2⟩
    have : X ≤ π / 2 + π / 8 := max_le (by linarith) (by linarith [hσ.2])
    linarith [hx.1, hx.2]
  set n := ⌈(X - x) / h⌉₊ with hn
  have hn1 : X - x ≤ n * h := by
    rw [← div_le_iff₀ hh]; exact Nat.le_ceil _
  have hn2 : (n : ℝ) * h < X - x + h := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (X - x) / h by positivity)
    rw [← hn, ← sub_lt_iff_lt_add, lt_div_iff₀ hh] at this
    linarith
  have hnh : 2 * π * (n : ℝ) / r = n * h := by rw [hhdef]; ring
  set X' := x + 2 * π * n / r with hX'
  have hX'1 : X ≤ X' := by linarith
  have hX'2 : X' ≤ X + h := by linarith
  have hre : ((x : ℂ) + s * I).re = x := by simp
  rw [factorExt_eq_prod_mul (n := n) hr hz (by rw [hre, ← hX']; linarith [hσ.1])
      (by rw [hre, ← hX']; linarith), norm_mul,
    show (x : ℂ) + s * I + 2 * π * n / r = (X' : ℂ) + s * I by rw [hX']; push_cast; ring]
  have hf := hfr _ (mem_image_of_mem (fun q : ℝ × ℝ => (q.1 : ℂ) + q.2 * I)
    (show (X', s) ∈ S from ⟨⟨hXσ.trans hX'1, hX'2.trans hXle⟩, hs⟩))
  rw [re_lob_add_mul_I (by linarith [hσ.1]) (by linarith)] at hf
  have hheight : height X' s ≤ height X s + ε / 4 := by
    have := hδS (X', s) ⟨⟨hXσ.trans hX'1, hX'2.trans hXle⟩, hs⟩ (X, s)
      ⟨⟨hXσ, by linarith⟩, hs⟩ (by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
          abs_of_nonneg (by linarith)]
        linarith [hh'.1])
    simp only [Function.comp, Real.dist_eq] at this
    linarith [(abs_lt.1 this).2]
  have hstep : ∀ j ∈ range n, ‖2 * Complex.sin ((x : ℂ) + s * I + (2 * j + 1) * π / r)‖ ≤
      Real.exp (L (X + h, s)) := fun j hj => by
    set u : ℝ := x + (2 * j + 1) * π / r with hu
    have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hj
    have hu1 : |u| ≤ X + h := by
      have h0 : 0 ≤ (2 * (j : ℝ) + 1) * π / r := by positivity
      have h1 : (2 * (j : ℝ) + 1) * π / r ≤ n * h := by
        rw [hhdef, show (n : ℝ) * (2 * π / r) = 2 * n * π / r by ring]
        gcongr
        linarith
      rw [abs_le]
      constructor <;> linarith [neg_le_abs x]
    rw [show (x : ℂ) + s * I + (2 * j + 1) * π / r = (u : ℂ) + s * I by rw [hu]; push_cast; ring,
      norm_mul, Complex.norm_ofNat,
      Real.exp_log (hpos (X + h, s) ⟨⟨by linarith, hXle⟩, hs⟩)]
    refine mul_le_mul_of_nonneg_left ((norm_sin_le_sqrt u s).trans (Real.sqrt_le_sqrt ?_))
      two_pos.le
    exact add_le_add (sq_le_sq.2 (hu1.trans (le_abs_self _))) le_rfl
  have hLle : L (X + h, s) ≤ L (X, s) + h / σ := by
    have h1 : 0 < 2 * Real.sqrt (X ^ 2 + Real.sinh s ^ 2) :=
      hpos (X, s) ⟨⟨hXσ, by linarith⟩, hs⟩
    have hX0 : 0 < X := hσ.1.trans_le hXσ
    have h2 : 2 * Real.sqrt ((X + h) ^ 2 + Real.sinh s ^ 2) ≤
        (1 + h / X) * (2 * Real.sqrt (X ^ 2 + Real.sinh s ^ 2)) := by
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩) two_pos.le
      rw [mul_pow, Real.sq_sqrt (by positivity), mul_add, ← mul_pow, one_add_mul,
        div_mul_cancel₀ _ hX0.ne']
      exact add_le_add le_rfl (le_mul_of_one_le_left (sq_nonneg _)
        (one_le_pow₀ (le_add_of_nonneg_right (by positivity))))
    refine (Real.log_le_log (hpos (X + h, s) ⟨⟨by linarith, hXle⟩, hs⟩) h2).trans ?_
    rw [Real.log_mul (by positivity) h1.ne', add_comm]
    refine add_le_add le_rfl ((Real.log_le_sub_one_of_pos (by positivity)).trans ?_)
    linarith [div_le_div_of_nonneg_left hh.le hσ.1 hXσ]
  have hprod : ‖∏ j ∈ range n, 2 * Complex.sin ((x : ℂ) + s * I + (2 * j + 1) * π / r)‖ ≤
      Real.exp (n * (L (X, s) + h / σ)) := by
    rw [norm_prod]
    refine (Finset.prod_le_prod (fun j _ => norm_nonneg _) hstep).trans ?_
    rw [Finset.prod_const, Finset.card_range, ← Real.exp_nat_mul]
    gcongr
  refine (mul_le_mul hprod hf (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hLD : |L (X, s)| ≤ D := hD (X, s) ⟨⟨hXσ, by linarith⟩, hs⟩
  have hnL : (n : ℝ) * (L (X, s) + h / σ) ≤ (X - x) / h * L (X, s) + D + 4 * π / σ := by
    have h1 : ((n : ℝ) - (X - x) / h) * L (X, s) ≤ D := by
      have h01 : (n : ℝ) - (X - x) / h ∈ Icc (0 : ℝ) 1 := by
        have := Nat.ceil_lt_add_one (show 0 ≤ (X - x) / h by positivity)
        have := Nat.le_ceil ((X - x) / h)
        rw [← hn] at *
        constructor <;> linarith
      nlinarith [le_abs_self (L (X, s)), abs_nonneg (L (X, s)), h01.1, h01.2]
    have h2 : (n : ℝ) * (h / σ) ≤ 4 * π / σ := by
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hσ.1.le
      linarith [neg_le_abs x, hσ.1]
    linarith
  have e : (X - x) / h * L (X, s) = r / (4 * π) * (2 * (X - x) * L (X, s)) := by
    rw [hhdef]; field_simp; ring
  have hE := hσE x hx s hs
  rw [shiftedEnvelope, ← hX] at hE
  have hr4 : 0 ≤ (r : ℝ) / (4 * π) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hE hr4, mul_le_mul_of_nonneg_left hheight hr4]

/-- The real terms are bounded by Lobachevsky's function. -/
theorem eventually_abs_inv_sineProduct_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, Odd r → ∀ a < r, |(sineProduct r a)⁻¹| ≤
      Real.exp (r / (4 * π) * (2 * Hyperbolic.lobachevsky (2 * π * a / r) + ε)) := by
  have hlog : Tendsto (fun r : ℕ => 32 * Real.log r / r) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using
      ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop).const_mul (32 : ℝ))
  filter_upwards [hlog.eventually_le_const (show 0 < ε / (4 * π) by positivity),
    eventually_ge_atTop 3] with r hr hr3 hodd a ha
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hsum : VolumeConjecture.oddRootLogFactorial r a = Real.log |sineProduct r a| := by
    rw [VolumeConjecture.oddRootLogFactorial, sineProduct, Finset.abs_prod, Real.log_prod]
    · refine Finset.sum_congr rfl fun j _ => ?_
      ring_nf
    · intro j hj
      have := sin_ne_zero_of_odd hodd j.succ_pos (j := j + 1)
        (by have := Finset.mem_range.1 hj; omega)
      push_cast at this
      exact abs_ne_zero.2 (mul_ne_zero two_ne_zero this)
  have h := (abs_le.1 (VolumeConjecture.abs_oddRootLogFactorial_add_le hodd hr3 ha)).1
  rw [hsum, show (a : ℝ) * (2 * π / r) = 2 * π * a / r by ring] at h
  have hQ : 0 < |sineProduct r a| := abs_pos.2 (sineProduct_ne_zero hodd ha)
  rw [abs_inv, ← Real.exp_log (inv_pos.2 hQ), Real.log_inv]
  refine Real.exp_le_exp.2 ?_
  rw [div_le_iff₀ hr0] at hr
  have : r / (4 * π) * ε = ε / (4 * π) * r := by ring
  have : r / (4 * π) * (2 * Hyperbolic.lobachevsky (2 * π * a / r)) =
      r / (2 * π) * Hyperbolic.lobachevsky (2 * π * a / r) := by ring
  rw [mul_add]
  linarith

end WRT.FigureEightAsymptotics

end
