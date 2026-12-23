/-
Tests for the evaluations of the coloured Jones invariants of fundamental shadow links.
-/
import Canon.Topology.Knot.FundamentalShadowLink
import Canon.Topology.Knot.FundamentalShadowLink.Basic.Sanity

/-!
# Tests of the evaluations of the coloured Jones invariants

* the evaluation is the lowest coefficient for any rational function with the values of the
  invariant; a normalising factor multiplies it by its own evaluation, and its absolute value is
  the product of those of the `6j`-symbols at the vertices;
* at all large levels it is the state sum of that level;
* on `oneVertex` with all colours `2`: a regular point at which the weights have poles, a pole and a
  zero of the invariant;
* with the colours `0, 1, 0`: the phase of the branch of `q^{1/2}`.
-/

noncomputable section

open Filter FurtherTheory QuantumGroup Topology

namespace FundamentalShadowLink.EvaluationSanity

variable {g : ℕ} (D : FundamentalShadowLink g) (c : ConnectedComponents D.link → ℕ) (n : ℕ)

/-- Any rational function with the values of the invariant gives its evaluation. -/
theorem coloredJonesEval_eq_of_ratFunc {J : RatFunc ℚ}
    (hJ : ∀ t : ℂ, coloredJonesInvariant D c t = J.eval (algebraMap ℚ ℂ) t) :
    D.coloredJonesEval n c =
      meromorphicTrailingCoeffAt (fun q => J.eval (algebraMap ℚ ℂ) (sqrtNearRoot n q))
        (Complex.exp (2 * Real.pi * Complex.I / n)) := by
  rw [coloredJonesEval_eq_invariant]
  exact congrArg (meromorphicTrailingCoeffAt · _) (funext fun _ => hJ _)

/-- The invariant is meromorphic in `q` at the root of unity. -/
theorem meromorphicAt_coloredJonesInvariant :
    MeromorphicAt (fun q => coloredJonesInvariant D c (sqrtNearRoot n q))
      (Complex.exp (2 * Real.pi * Complex.I / n)) := by
  obtain ⟨J, hJ⟩ := exists_coloredJonesInvariant_eq_eval D c
  rw [hJ]
  exact meromorphicAt_comp_sqrtNearRoot (meromorphicNFAt_eval J _).meromorphicAt

/-- **Evaluation is multiplicative**: a factor by which the invariant is normalised enters by its own
lowest coefficient, also where it has a pole or a zero. -/
theorem mul_coloredJonesEval {f : ℂ → ℂ}
    (hf : MeromorphicAt f (Complex.exp (2 * Real.pi * Complex.I / n))) :
    meromorphicTrailingCoeffAt (fun q => f q * coloredJonesInvariant D c (sqrtNearRoot n q))
        (Complex.exp (2 * Real.pi * Complex.I / n)) =
      meromorphicTrailingCoeffAt f (Complex.exp (2 * Real.pi * Complex.I / n)) *
        D.coloredJonesEval n c := by
  rw [coloredJonesEval_eq_invariant]
  exact hf.meromorphicTrailingCoeffAt_mul (meromorphicAt_coloredJonesInvariant D c n)

/-- The absolute value is the product over the vertices of those of the `6j`-symbols. -/
theorem norm_coloredJonesEval_eq_prod : ‖D.coloredJonesEval n c‖ =
    ∏ v, sixJLeadingAbs n fun j => (c (D.strand v j) : ℚ) / 2 :=
  Sanity.norm_coloredJonesEval_eq_prod D c n

/-- The roots `e^{πi/r}` tend to `1`. -/
theorem tendsto_halfRoot : Tendsto halfRoot atTop (𝓝[≠] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : Tendsto (fun r : ℕ => Real.pi * Complex.I / (r : ℂ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    exact (by simpa using h.cexp : Tendsto (fun r : ℕ => Complex.exp (Real.pi * Complex.I / r)) atTop
      (𝓝 1))
  · filter_upwards [eventually_ge_atTop 2] with r hr h
    exact halfRoot_sub_inv_ne_zero hr (by simp [Set.mem_singleton_iff.1 h])

/-- **At all large levels the evaluation is the state sum of that level.** -/
theorem eventually_coloredJonesEval_eq_levelStateSum :
    ∀ᶠ r : ℕ in atTop, D.coloredJonesEval r c = Sanity.levelStateSum D r c := by
  obtain ⟨J, hJ⟩ := exists_coloredJonesInvariant_eq_eval D c
  rcases eq_or_ne J 0 with rfl | h0
  · filter_upwards [Sanity.eventually_levelStateSum_eq_coloredJonesInvariant D c] with r hr
    rw [hr, coloredJonesEval_eq_invariant, hJ]
    simp [meromorphicTrailingCoeffAt_const]
  have hev := (eventually_eval₂_ne_zero (RatFunc.num_ne_zero h0)).and
    (eventually_eval₂_ne_zero J.denom_ne_zero)
  filter_upwards [Sanity.eventually_levelStateSum_eq_coloredJonesInvariant D c,
    tendsto_halfRoot.eventually (hev.filter_mono (nhdsNE_le_cofinite _))] with r hr ⟨h1, h2⟩
  rw [← sqrtNearRoot_self r] at h1 h2
  have han : ∀ P : Polynomial ℚ, AnalyticAt ℂ
      (fun q => P.eval₂ (algebraMap ℚ ℂ) (sqrtNearRoot r q))
      (Complex.exp (2 * Real.pi * Complex.I / r)) :=
    fun P => (analyticAt_sqrtNearRoot r).aeval_polynomial P
  rw [hr, coloredJonesEval_eq_invariant, hJ]
  refine (((han J.num).div (han J.denom) h2).meromorphicTrailingCoeffAt_of_ne_zero
    (div_ne_zero h1 h2)).trans ?_
  rw [Pi.div_apply, sqrtNearRoot_self]
  rfl

/-- The branch is a square root everywhere. -/
theorem sqrtNearRoot_sq (q : ℂ) : sqrtNearRoot n q ^ 2 = q := by
  rw [sqrtNearRoot, mul_pow, cpow_half_sq, ← Complex.exp_nat_mul,
    show ((2 : ℕ) : ℂ) * (Real.pi * Complex.I / n) = 2 * Real.pi * Complex.I / n by push_cast; ring,
    mul_div_cancel₀ _ (Complex.exp_ne_zero _)]

/-- On `oneVertex` with all colours `2` the invariant is a function of `q` alone. -/
theorem coloredJonesEval_two : Sanity.oneVertex.coloredJonesEval n (fun _ => 2) =
    meromorphicTrailingCoeffAt (fun q => q * (q ^ 2 - q + 1) / ((q ^ 2 + q + 1) * (q ^ 2 + 1)))
      (Complex.exp (2 * Real.pi * Complex.I / n)) := by
  have h4 : ∀ q, sqrtNearRoot n q ^ 4 = q ^ 2 := fun q => by
    rw [← sqrtNearRoot_sq n q, ← pow_mul, sqrtNearRoot_sq]
  rw [coloredJonesEval_eq_invariant, Sanity.coloredJonesInvariant_two]
  simp only [sqrtNearRoot_sq, h4]

/-- At `q = -1` each weight has a pole or a zero and the invariant has the value `-3/2`. -/
theorem coloredJonesEval_two_two :
    Sanity.oneVertex.coloredJonesEval 2 (fun _ => 2) = -3 / 2 := by
  have hp : Complex.exp (2 * Real.pi * Complex.I / (2 : ℕ)) = -1 := by
    rw [show (2 * Real.pi * Complex.I / (2 : ℕ) : ℂ) = Real.pi * Complex.I by push_cast; ring,
      Complex.exp_pi_mul_I]
  have h : AnalyticAt ℂ (fun q : ℂ => q * (q ^ 2 - q + 1) / ((q ^ 2 + q + 1) * (q ^ 2 + 1))) (-1) :=
    AnalyticAt.div (by fun_prop) (by fun_prop) (by norm_num)
  rw [coloredJonesEval_two, hp, h.meromorphicTrailingCoeffAt_of_ne_zero (by norm_num)]
  norm_num

/-- At `q = e^{2πi/3}` there is a pole, and the coefficient is `1 + i/√3`. -/
theorem coloredJonesEval_two_three :
    Sanity.oneVertex.coloredJonesEval 3 (fun _ => 2) = 1 + Complex.I / √3 := by
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h0 : ((√3 : ℝ) : ℂ) ≠ 0 := fun h => by norm_num [h] at h3
  set p := Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ)) with hp
  have hp1 : p = -(1 / 2) + √3 / 2 * Complex.I := by
    rw [hp, show (2 * Real.pi * Complex.I / (3 : ℕ) : ℂ) = ((Real.pi - Real.pi / 3 : ℝ) : ℂ) *
      Complex.I by push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast
    ring
  have hp2 : p ^ 2 = -p - 1 := by
    rw [hp1]
    linear_combination (Complex.I ^ 2 / 4) * h3 + 3 / 4 * Complex.I_sq
  have hp0 : p ≠ 0 := Complex.exp_ne_zero _
  have hp3 : p + p + 1 = √3 * Complex.I := by rw [hp1]; ring
  have hden : (p + p + 1) * (p ^ 2 + 1) ≠ 0 := by
    rw [hp3, hp2, show -p - 1 + 1 = -p by ring]
    exact mul_ne_zero (mul_ne_zero h0 Complex.I_ne_zero) (neg_ne_zero.2 hp0)
  have hg : AnalyticAt ℂ (fun q => q * (q ^ 2 - q + 1) / ((q + p + 1) * (q ^ 2 + 1))) p :=
    AnalyticAt.div (by fun_prop) (by fun_prop) hden
  have e : (1 + Complex.I / √3) * (p + p + 1) = 2 * p := by
    rw [hp3, hp1]
    field_simp
    linear_combination Complex.I_sq
  have hv : p * (p ^ 2 - p + 1) / ((p + p + 1) * (p ^ 2 + 1)) = 1 + Complex.I / √3 := by
    rw [div_eq_iff hden, ← mul_assoc, e]
    linear_combination -p * hp2
  rw [coloredJonesEval_two, ← hp, hg.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE (n := -1)]
  · exact hv
  · refine div_ne_zero (mul_ne_zero hp0 ?_) hden
    rw [show p ^ 2 - p + 1 = -2 * p by linear_combination hp2]
    exact mul_ne_zero (by norm_num) hp0
  · filter_upwards [self_mem_nhdsWithin] with q hq
    have hq' : q - p ≠ 0 := sub_ne_zero.2 hq
    rw [show q ^ 2 + q + 1 = (q - p) * (q + p + 1) by linear_combination hp2, zpow_neg_one,
      smul_eq_mul, mul_assoc (q - p)]
    field_simp

/-- At `q = e^{πi/3}` there is a zero, and the coefficient is `(3 + i√3)/4`. -/
theorem coloredJonesEval_two_six :
    Sanity.oneVertex.coloredJonesEval 6 (fun _ => 2) = (3 + Complex.I * √3) / 4 := by
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  set p := Complex.exp (2 * Real.pi * Complex.I / (6 : ℕ)) with hp
  have hp1 : p = 1 / 2 + √3 / 2 * Complex.I := by
    rw [hp, show (2 * Real.pi * Complex.I / (6 : ℕ) : ℂ) = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast
    ring
  have hp2 : p ^ 2 = p - 1 := by
    rw [hp1]
    linear_combination (Complex.I ^ 2 / 4) * h3 + 3 / 4 * Complex.I_sq
  have hp0 : p ≠ 0 := Complex.exp_ne_zero _
  have hden : (p ^ 2 + p + 1) * (p ^ 2 + 1) = 2 * p ^ 2 := by
    linear_combination (p ^ 2 + 2 * p + 1) * hp2
  have hg : AnalyticAt ℂ (fun q => q * (q + p - 1) / ((q ^ 2 + q + 1) * (q ^ 2 + 1))) p := by
    refine AnalyticAt.div (by fun_prop) (by fun_prop) ?_
    rw [hden]
    exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hp0)
  have hv : p * (p + p - 1) / ((p ^ 2 + p + 1) * (p ^ 2 + 1)) = (3 + Complex.I * √3) / 4 := by
    have e : (3 + Complex.I * √3) / 4 * (2 * p) = p + p - 1 := by
      rw [hp1]
      linear_combination (Complex.I ^ 2 / 4) * h3 + 3 / 4 * Complex.I_sq
    rw [hden, div_eq_iff (mul_ne_zero two_ne_zero (pow_ne_zero 2 hp0))]
    linear_combination -p * e
  rw [coloredJonesEval_two, ← hp, hg.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE (n := 1)]
  · exact hv
  · refine hv.trans_ne fun h => ?_
    have := congrArg Complex.re h
    simp at this
  · refine Eventually.of_forall fun q => ?_
    simp only [zpow_one, smul_eq_mul, ← mul_div_assoc]
    congr 1
    linear_combination q * hp2

/-- The colours `0, 1, 0` on `oneVertex`: for `n ≥ 3` the value is `-1/(2 cos (π/n))`, whose sign is
that of the branch of `q^{1/2}`. -/
theorem coloredJonesEval_oddColour {n : ℕ} (hn : 3 ≤ n) :
    Sanity.oneVertex.coloredJonesEval n Sanity.oddColour =
      ((-(2 * Real.cos (Real.pi / n))⁻¹ : ℝ) : ℂ) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hcos : 0 < Real.cos (Real.pi / n) := by
    refine Real.cos_pos_of_mem_Ioo ⟨(neg_neg_of_pos (by positivity)).trans (by positivity), ?_⟩
    exact div_lt_div_of_pos_left Real.pi_pos two_pos (by linarith)
  have h0 := halfRoot_ne_zero n
  have hz : halfRoot n ^ 2 + 1 = 2 * Real.cos (Real.pi / n) * halfRoot n := by
    have e : halfRoot n = Complex.exp (((Real.pi / n : ℝ) : ℂ) * Complex.I) := by
      rw [halfRoot]
      congr 1
      push_cast
      ring
    rw [Complex.ofReal_cos, Complex.two_cos, neg_mul, Complex.exp_neg, ← e]
    field_simp
  have hne : halfRoot n ^ 2 + 1 ≠ 0 := by
    rw [hz]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast hcos.ne')) h0
  have h : AnalyticAt ℂ (fun q => -sqrtNearRoot n q / (sqrtNearRoot n q ^ 2 + 1))
      (Complex.exp (2 * Real.pi * Complex.I / n)) :=
    (analyticAt_sqrtNearRoot n).neg.div (((analyticAt_sqrtNearRoot n).pow 2).add analyticAt_const)
      (by simpa only [Pi.add_apply, Pi.pow_apply, sqrtNearRoot_self] using hne)
  have hv : -halfRoot n / (halfRoot n ^ 2 + 1) = ((-(2 * Real.cos (Real.pi / n))⁻¹ : ℝ) : ℂ) := by
    rw [hz]
    push_cast
    field_simp
  rw [coloredJonesEval_eq_invariant, Sanity.coloredJonesInvariant_oddColour,
    h.meromorphicTrailingCoeffAt_of_ne_zero] <;> rw [sqrtNearRoot_self]
  · exact hv
  · exact div_ne_zero (neg_ne_zero.2 h0) hne

end FundamentalShadowLink.EvaluationSanity

end
