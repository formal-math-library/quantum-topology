/-
Tests for quantum modularity.
-/
import Canon.Lemmas.Links3.VolumeConjecture.MoebiusDenominator
import Canon.Lemmas.Links3.VolumeConjecture.PeriodicQuantumModular
import Canon.Published3.VolumeConjecture.QuantumModular

/-!
# Tests for quantum modularity

The power `3 / 2` of the denominator is quantum modular with the rate `0` and constant series.  The
rate of a quantum modular function is unique unless a constant term vanishes, and so are the
coefficients.  For a periodic function it is enough to find a series for each matrix. -/

namespace Published3

namespace QuantumModularSanity

open scoped Real MatrixGroups

open Filter Asymptotics Topology

/-- Value. For `γ = (1 0; 1 1)`, so that `γ⁻¹ ∞ = -1`, the parameter at `x = 1` is `π i`. -/
theorem modularityParameter_one (γ : SL(2, ℤ)) (hγ : γ.1 = !![1, 0; 1, 1]) :
    modularityParameter γ 1 = π * Complex.I := by
  simp only [modularityParameter, hγ]
  norm_num
  ring

/-- Value. For `ħ = π / 2` and `V = 0` the leading part is `4 ^ (3 / 2) = 8`. -/
theorem modularityFactor_half_pi : modularityFactor 0 (π / 2) = 8 := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 : (2 * π / (π / 2) : ℂ) = (4 : ℝ) := by
    push_cast
    field_simp
    norm_num
  have h2 : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
    norm_num
  have h3 : ((4 : ℝ) : ℂ) ^ (3 / 2 : ℂ) = 8 := by
    have h4 := Complex.ofReal_cpow (zero_le_four (α := ℝ)) (3 / 2)
    rw [h2] at h4
    push_cast at h4 ⊢
    exact h4.symm
  rw [modularityFactor, zero_div, Complex.exp_zero, mul_one, h1, h3]

/-! ### The power `3 / 2` of the denominator -/

/-- The distance `x - γ⁻¹ ∞ = x + d / c`. -/
def dist (γ : SL(2, ℤ)) (x : ℚ) : ℚ := x + γ 1 1 / γ 1 0

/-- The small parameter is `2 π i / (x - γ⁻¹ ∞)`. -/
theorem parameter_eq (γ : SL(2, ℤ)) (x : ℚ) :
    modularityParameter γ x = 2 * π * Complex.I / ((dist γ x : ℝ) : ℂ) := by
  simp [modularityParameter, dist]

/-- The distance from `γ⁻¹ ∞` tends to infinity. -/
theorem tendsto_dist (γ : SL(2, ℤ)) : Tendsto (fun x => ((dist γ x : ℚ) : ℝ)) atTop atTop :=
  tendsto_ratCast_atTop_iff.2 (tendsto_atTop_add_const_right _ _ tendsto_id)

/-- The small parameter tends to zero. -/
theorem tendsto_parameter (γ : SL(2, ℤ)) : Tendsto (modularityParameter γ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x => ((dist γ x : ℝ) : ℂ)⁻¹) atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_inv_atTop_zero.comp (tendsto_dist γ))
    simpa [Function.comp_def] using this
  have h2 := h1.const_mul (2 * π * Complex.I)
  rw [mul_zero] at h2
  exact h2.congr fun x => by rw [parameter_eq, div_eq_mul_inv]

/-- `2 π / ħ = (x - γ⁻¹ ∞) / i`. -/
theorem two_pi_div (γ : SL(2, ℤ)) (x : ℚ) :
    2 * π / modularityParameter γ x = ((dist γ x : ℝ) : ℂ) * -Complex.I := by
  have h : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [parameter_eq]
  rcases eq_or_ne (dist γ x : ℝ) 0 with h0 | h0
  · simp [h0]
  · have h1 : ((dist γ x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h0
    field_simp
    simp

/-- The power `3 / 2` of the denominator of a rational number. -/
noncomputable def denPower (x : ℚ) : ℂ := ((x.den : ℝ) ^ (3 / 2 : ℝ) : ℝ)

/-- A multiple of `denPower` is quantum modular with the rate `0` if the factor is constant for
large `x` of bounded denominator and for the images of these `x` under `γ`. -/
theorem isQuantumModular_mul {w : ℚ → ℂ} {a b : ℂ}
    (hwa : ∀ D, ∀ᶠ x : ℚ in atTop ⊓ 𝓟 {x : ℚ | x.den ≤ D}, w x = a)
    (hwb : ∀ γ : SL(2, ℤ), γ 1 0 ≠ 0 → ∀ᶠ x : ℚ in atTop,
      w ((γ 0 0 * x + γ 0 1) / (γ 1 0 * x + γ 1 1)) = b) :
    IsQuantumModular (fun x => w x * denPower x) 0
      (fun α => b / a * (denPower α / (-Complex.I) ^ (3 / 2 : ℂ)))
        fun _ n => if n = 0 then 1 else 0 := by
  refine fun α M N => ⟨1, fun γ hc hγ => ?_⟩
  have hden : |(γ 1 0 : ℝ)| = α.den := by
    have h1 := γ.det_coe
    rw [Matrix.det_fin_two] at h1
    have h2 := den_div_of_isCoprime (m := γ 0 0) hc ⟨γ 1 1, -γ 0 1, by linear_combination h1⟩
    rw [hγ] at h2
    exact_mod_cast congrArg (fun k : ℤ => (k : ℝ)) h2.symm
  have hev : ∀ᶠ x : ℚ in atTop, 0 < dist γ x :=
    (tendsto_ratCast_atTop_iff.1 (tendsto_dist γ)).eventually_gt_atTop 0
  filter_upwards [hwa N, (hwb γ hc).filter_mono inf_le_left, hev.filter_mono inf_le_left,
    (eventually_modularityParameter_ne_zero γ).filter_mono inf_le_left] with x h1 h2 h3 h0
  have hval : w (((γ 0 0 : ℚ) * x + γ 0 1) / ((γ 1 0 : ℚ) * x + γ 1 1)) *
            denPower (((γ 0 0 : ℚ) * x + γ 0 1) / ((γ 1 0 : ℚ) * x + γ 1 1)) / (w x * denPower x) /
          modularityFactor 0 (modularityParameter γ x) =
      b / a * (denPower α / (-Complex.I) ^ (3 / 2 : ℂ)) := by
    rw [modularityFactor, zero_div, Complex.exp_zero, mul_one, h1, h2, two_pi_div,
      mul_div_mul_comm, mul_div_assoc, denPower, denPower, dist, moebius_den_rpow γ hc h3, hden,
      denPower]
  rw [div_eq_iff (modularityFactor_ne_zero h0)] at hval
  cases M with
  | zero => exact ⟨1, by simp, by simpa [mul_comm] using hval⟩
  | succ M => exact ⟨0, by simp, by simpa [Finset.sum_ite_eq', mul_comm] using hval⟩

/-- Example. The power `3 / 2` of the denominator is quantum modular with the rate `0`, and the
series are constant. -/
theorem isQuantumModular_denPower : IsQuantumModular denPower 0
    (fun α => denPower α / (-Complex.I) ^ (3 / 2 : ℂ)) fun _ n => if n = 0 then 1 else 0 := by
  simpa using isQuantumModular_mul (w := fun _ => 1) (a := 1) (b := 1)
    (fun _ => Eventually.of_forall fun _ => rfl) fun _ _ => Eventually.of_forall fun _ => rfl

/-- The factor `1` for rational numbers with a small denominator, and `2` for the others. -/
def jump (x : ℚ) : ℂ := if (x.den : ℚ) ≤ |x| then 1 else 2

/-- Example. The expansions concern rational numbers of bounded denominator only: the function
remains quantum modular if its values are doubled where the denominator is larger than the absolute
value. -/
theorem isQuantumModular_jump : IsQuantumModular (fun x => jump x * denPower x) 0
    (fun α => 2 / 1 * (denPower α / (-Complex.I) ^ (3 / 2 : ℂ)))
      fun _ n => if n = 0 then 1 else 0 := by
  refine isQuantumModular_mul (fun D => ?_) fun γ hc => ?_
  · filter_upwards [(eventually_ge_atTop (D : ℚ)).filter_mono inf_le_left,
      mem_inf_of_right (mem_principal_self _)] with x h1 h2
    have h3 : (x.den : ℚ) ≤ D := by exact_mod_cast h2
    exact if_pos (h3.trans (h1.trans (le_abs_self x)))
  · have hev := (tendsto_ratCast_atTop_iff.1 (tendsto_dist γ)).eventually_gt_atTop
      (|(γ 0 0 : ℚ)| + 1)
    filter_upwards [hev] with x hx
    refine if_neg (not_le.2 ?_)
    have hc1 : (1 : ℚ) ≤ |(γ 1 0 : ℚ)| := by exact_mod_cast Int.one_le_abs hc
    have hc' : (γ 1 0 : ℚ) ≠ 0 := by exact_mod_cast hc
    have hy : 1 ≤ dist γ x := by linarith [abs_nonneg (γ 0 0 : ℚ)]
    have h1 : (γ 1 0 : ℚ) * x + γ 1 1 = γ 1 0 * dist γ x := by
      rw [dist, mul_add, mul_div_cancel₀ _ hc']
    have hdet : (γ 0 0 : ℚ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      have := γ.det_coe
      rw [Matrix.det_fin_two] at this
      exact_mod_cast this
    have h2 : ((γ 0 0 : ℚ) * x + γ 0 1) / (γ 1 0 * x + γ 1 1) =
        γ 0 0 / γ 1 0 - 1 / (γ 1 0 * (γ 1 0 * dist γ x)) := by
      have h3 : γ 1 0 * dist γ x ≠ 0 := mul_ne_zero hc' (by linarith)
      rw [h1, eq_sub_iff_add_eq, div_add_div _ _ h3 (mul_ne_zero hc' h3), div_eq_div_iff
        (mul_ne_zero h3 (mul_ne_zero hc' h3)) hc', ← h1]
      linear_combination -(γ 1 0 : ℚ) * (γ 1 0 * x + γ 1 1) * hdet
    have h4 : |((γ 0 0 : ℚ) * x + γ 0 1) / (γ 1 0 * x + γ 1 1)| ≤ |(γ 0 0 : ℚ)| + 1 := by
      rw [h2]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_div]
        exact div_le_self (abs_nonneg _) hc1
      · rw [abs_div, abs_one, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < dist γ x)]
        exact div_le_one_of_le₀ (one_le_mul_of_one_le_of_one_le hc1
          (one_le_mul_of_one_le_of_one_le hc1 hy)) (by positivity)
    have h5 : dist γ x ≤ ((((γ 0 0 : ℚ) * x + γ 0 1) / (γ 1 0 * x + γ 1 1)).den : ℚ) := by
      rw [moebius_den γ x (by rw [h1]; exact mul_ne_zero hc' (by linarith)), h1, abs_mul,
        abs_of_pos (by linarith : 0 < dist γ x)]
      have h6 : (1 : ℚ) ≤ x.den := by exact_mod_cast x.den_pos
      nlinarith [mul_le_mul hc1 h6 zero_le_one (abs_nonneg _)]
    exact h4.trans_lt (hx.trans_le h5)

/-! ### The rate -/

/-- Rational numbers with a given fractional part `1 / D` tend to infinity with bounded denominator.
-/
theorem tendsto_natCast_add (D : ℕ) :
    Tendsto (fun k : ℕ => (k : ℚ) + 1 / D) atTop (atTop ⊓ 𝓟 {x : ℚ | x.den ≤ D + 1}) := by
  refine tendsto_inf.2 ⟨tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop,
    tendsto_principal.2 (Eventually.of_forall fun k => ?_)⟩
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · simp
  · have h1 := Rat.add_den_dvd (k : ℚ) (1 / D)
    have h2 : ((1 / D : ℚ)).den = D := by
      rw [one_div, Rat.inv_natCast_den_of_pos hD]
    rw [h2, Rat.den_natCast, one_mul] at h1
    exact (Nat.le_of_dvd hD h1).trans (Nat.le_succ D)

/-- The quotients that are expanded tend to the constant term. -/
theorem tendsto_quotient {J : ℚ → ℂ} {V : ℂ} {γ : SL(2, ℤ)} {φ : ℕ → ℂ} {D : ℕ}
    (h : (fun x : ℚ =>
      J ((γ 0 0 * x + γ 0 1) / (γ 1 0 * x + γ 1 1)) / J x /
          modularityFactor V (modularityParameter γ x) -
        ∑ k ∈ Finset.range 1, φ k * modularityParameter γ x ^ k)
      =O[atTop ⊓ 𝓟 {x : ℚ | x.den ≤ D}] fun x => modularityParameter γ x ^ 1) :
    Tendsto (fun x : ℚ => J ((γ 0 0 * x + γ 0 1) / (γ 1 0 * x + γ 1 1)) / J x /
          (2 * π / modularityParameter γ x) ^ (3 / 2 : ℂ) /
            Complex.exp (V / modularityParameter γ x)) (atTop ⊓ 𝓟 {x : ℚ | x.den ≤ D})
      (𝓝 (φ 0)) := by
  have h1 := h.trans_tendsto (by simpa using (tendsto_parameter γ).mono_left inf_le_left)
  have h2 := h1.add_const (φ 0)
  rw [zero_add] at h2
  refine h2.congr fun x => ?_
  rw [Finset.sum_range_one, pow_zero, mul_one, sub_add_cancel, modularityFactor,
    div_mul_eq_div_div]

/-- A number whose multiples `w / D` are all periods of the exponential function is `0`. -/
theorem eq_zero_of_exp {w : ℂ} (h : ∀ D : ℕ, 0 < D → Complex.exp (w / D) = 1) : w = 0 := by
  obtain ⟨D, hD⟩ := exists_nat_gt ‖w‖
  have hD0 : (0 : ℝ) < D := (norm_nonneg w).trans_lt hD
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (h D (by exact_mod_cast hD0))
  have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hD0.ne'
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [Int.cast_zero, zero_mul, div_eq_zero_iff] at hn
    exact hn.resolve_right hDc
  · exfalso
    have h1 := congrArg norm hn
    have h2 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    rw [norm_div, Complex.norm_natCast, norm_mul, norm_mul, norm_mul, Complex.norm_I,
      Complex.norm_intCast, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos] at h1
    have h3 : ‖w‖ / D < 1 := (div_lt_one hD0).2 hD
    nlinarith [Real.two_le_pi]

/-- Property. The rate of a quantum modular function is unique if the constant term of the expansion
at `0` does not vanish. -/
theorem rate_unique {J : ℚ → ℂ} {V V' : ℂ} {C C' : ℚ → ℂ} {D D' : ℚ → ℕ → ℂ}
    (h : IsQuantumModular J V C D) (h' : IsQuantumModular J V' C' D') (h0 : C 0 * D 0 0 ≠ 0)
    (h0' : C' 0 * D' 0 0 ≠ 0) : V = V' := by
  have hc : ModularGroup.S 1 0 ≠ 0 := by simp [ModularGroup.S]
  have hα : ((ModularGroup.S 0 0 : ℤ) : ℚ) / (ModularGroup.S 1 0 : ℤ) = 0 := by
    simp [ModularGroup.S]
  replace h := h.isBigO hc
  replace h' := h'.isBigO hc
  rw [hα] at h h'
  set φ : ℕ → ℂ := fun n => C 0 * D 0 n
  set φ' : ℕ → ℂ := fun n => C' 0 * D' 0 n
  have hφ : φ 0 ≠ 0 := h0
  have hφ' : φ' 0 ≠ 0 := h0'
  set w : ℂ := (V - V') / (2 * π * Complex.I) with hw
  have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have hS : ∀ x : ℚ, (V - V') / modularityParameter ModularGroup.S x = w * x := fun x => by
    have : modularityParameter ModularGroup.S x = 2 * π * Complex.I / x := by
      simp [modularityParameter, ModularGroup.S]
    rw [this, hw, div_div_eq_mul_div, div_mul_eq_mul_div]
  have key : ∀ A a a' : ℂ, A ≠ 0 → A / Complex.exp a' / (A / Complex.exp a) =
      Complex.exp (a - a') := fun A a a' hA => by
    rw [div_div_div_cancel_left' _ _ hA, Complex.exp_sub]
  have hlim : ∀ D : ℕ, Tendsto (fun x : ℚ => Complex.exp (w * x))
      (atTop ⊓ 𝓟 {x : ℚ | x.den ≤ D}) (𝓝 (φ' 0 / φ 0)) := fun D => by
    have h1 := tendsto_quotient (h 1 D)
    have h2 := (tendsto_quotient (h' 1 D)).div h1 hφ
    refine h2.congr' ((h1.eventually_ne hφ).mono fun x hx => ?_)
    refine (key _ _ _ (div_ne_zero_iff.1 hx).1).trans ?_
    rw [← sub_div, hS]
  have hC : φ' 0 / φ 0 ≠ 0 := div_ne_zero hφ' hφ
  have hw0 : w = 0 := eq_zero_of_exp fun D hD => by
    have h1 := (hlim (0 + 1)).comp (tendsto_natCast_add 0)
    have h2 := (hlim (D + 1)).comp (tendsto_natCast_add D)
    have h3 : Tendsto (fun k : ℕ => Complex.exp (w * ((k : ℚ) + 1 / (0 : ℕ) : ℚ)) *
        Complex.exp (w / D)) atTop (𝓝 (φ' 0 / φ 0)) := h2.congr fun k => by
      rw [Function.comp_apply, ← Complex.exp_add]
      push_cast
      congr 1
      simp
      ring
    exact mul_left_cancel₀ hC ((tendsto_nhds_unique (h1.mul_const _) h3).trans (mul_one _).symm)
  rw [hw, div_eq_zero_iff] at hw0
  exact sub_eq_zero.1 (hw0.resolve_right hpi)

/-- Non-example. The power `3 / 2` of the denominator is not quantum modular with another rate and a
constant term. -/
theorem not_isQuantumModular_denPower {V : ℂ} (hV : V ≠ 0) {C : ℚ → ℂ} {D : ℚ → ℕ → ℂ}
    (h0 : C 0 * D 0 0 ≠ 0) : ¬ IsQuantumModular denPower V C D := fun h => by
  refine hV (rate_unique h isQuantumModular_denPower h0 ?_)
  simp [denPower, Complex.cpow_eq_zero_iff]

/-! ### The coefficients -/

/-- Property. The products of the constants and the coefficients are determined by the function and
its rate. -/
theorem coefficient_unique {J : ℚ → ℂ} {V : ℂ} {C C' : ℚ → ℂ} {D D' : ℚ → ℕ → ℂ}
    (h : IsQuantumModular J V C D) (h' : IsQuantumModular J V C' D') (α : ℚ) (n : ℕ) :
    C α * D α n = C' α * D' α n := by
  obtain ⟨γ, hc, hγ⟩ : ∃ γ : SL(2, ℤ), γ 1 0 ≠ 0 ∧ ((γ 0 0 : ℤ) : ℚ) / (γ 1 0 : ℤ) = α := by
    obtain ⟨u, v, huv⟩ : IsCoprime α.num (α.den : ℤ) :=
      Int.isCoprime_iff_gcd_eq_one.2 (by simpa [Int.gcd] using α.reduced)
    exact ⟨⟨!![α.num, -v; α.den, u], by rw [Matrix.det_fin_two_of]; linear_combination huv⟩,
      by simp, by simpa using α.num_div_den⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have h1 := (h.isBigO hc (n + 1) 1).sub (h'.isBigO hc (n + 1) 1)
  rw [hγ] at h1
  -- the expansions differ in the last term only
  have h2 : (fun x => (C' α * D' α n - C α * D α n) * modularityParameter γ x ^ n)
      =O[atTop ⊓ 𝓟 {x : ℚ | x.den ≤ 1}] fun x => modularityParameter γ x ^ (n + 1) := by
    refine h1.congr_left fun x => ?_
    have h3 : ∀ k ∈ Finset.range n, C α * D α k * modularityParameter γ x ^ k =
        C' α * D' α k * modularityParameter γ x ^ k := fun k hk => by
      rw [ih k (Finset.mem_range.1 hk)]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_congr rfl h3]
    ring
  have h3 : (fun _ => C' α * D' α n - C α * D α n) =O[atTop ⊓ 𝓟 {x : ℚ | x.den ≤ 1}]
      modularityParameter γ := by
    obtain ⟨K, hK⟩ := h2.bound
    refine .of_bound K ?_
    filter_upwards [hK, (eventually_modularityParameter_ne_zero γ).filter_mono inf_le_left]
      with x h3 h0
    rw [norm_mul, norm_pow, norm_pow, pow_succ', ← mul_assoc] at h3
    exact le_of_mul_le_mul_right h3 (pow_pos (norm_pos_iff.2 h0) n)
  have h4 := h3.trans_tendsto ((tendsto_parameter γ).mono_left inf_le_left)
  have : (atTop ⊓ 𝓟 {x : ℚ | x.den ≤ 1}).NeBot := by
    have := (tendsto_natCast_add 0).neBot
    simpa using this
  exact (sub_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h4)).symm

/-- Property. For a periodic function, such as a function of `exp (2 π i x)`, it is enough to find a
series for each matrix `γ`. -/
theorem exists_isQuantumModular_iff_of_periodic {J : ℚ → ℂ} {V : ℂ}
    (hJ : ∀ (x : ℚ) (m : ℤ), J (x + m) = J x) :
    (∃ D : ℚ → ℕ → ℂ, (∀ α, D α 0 ≠ 0) ∧ IsQuantumModular J V 1 D) ↔
      ∀ γ : SL(2, ℤ), γ 1 0 ≠ 0 → ∃ φ : ℕ → ℂ, φ 0 ≠ 0 ∧ ∀ M N : ℕ,
        (fun x : ℚ =>
          J ((γ 0 0 * x + γ 0 1) / (γ 1 0 * x + γ 1 1)) / J x /
              modularityFactor V (modularityParameter γ x) -
            ∑ n ∈ Finset.range M, φ n * modularityParameter γ x ^ n)
          =O[atTop ⊓ 𝓟 {x : ℚ | x.den ≤ N}] fun x => modularityParameter γ x ^ M :=
  ⟨fun ⟨D, h0, h⟩ γ hc => ⟨_, h0 (γ 0 0 / γ 1 0), fun M N => by simpa using h.isBigO hc M N⟩,
    exists_isQuantumModular_of_periodic hJ⟩

end QuantumModularSanity

end Published3
