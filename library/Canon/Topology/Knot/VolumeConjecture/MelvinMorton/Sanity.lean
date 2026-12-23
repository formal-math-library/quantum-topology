import Canon.Topology.Knot.VolumeConjecture.MelvinMorton
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution

noncomputable section

open Filter Complex LaurentPolynomial PowerSeries
open scoped Real Topology

namespace ChernSimons

/-- Along the classical limit, `f(N, k) → L` iff `f(N, N) → L` (the volume conjecture's `k = N`). -/
theorem tendsto_classicalLimit_iff {β : Type*} {l : Filter β} (f : ℕ × ℂ → β) :
    Tendsto f classicalLimit l ↔ Tendsto (fun N : ℕ ↦ f (N, N)) atTop l := by
  unfold classicalLimit
  exact tendsto_map'_iff

/-- Along the classical limit, `N / k → 1`. -/
theorem tendsto_ratio_classicalLimit :
    Tendsto (fun p : ℕ × ℂ ↦ (p.1 : ℂ) / p.2) classicalLimit (𝓝 1) := by
  unfold classicalLimit
  rw [tendsto_map'_iff]
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
  have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp [div_self this]

theorem MelvinMortonSanity.tendsto_natCast_cocompact :
    Tendsto (fun N : ℕ ↦ (N : ℂ)) atTop (cocompact ℂ) := by
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  simpa using tendsto_natCast_atTop_atTop

theorem MelvinMortonSanity.eventually_doubleScalingLimit (a : ℂ) :
    ∀ᶠ p : ℕ × ℂ in doubleScalingLimit a, 1 ≤ p.1 ∧ (p.1 : ℂ) = a * p.2 ∧ p.2 ≠ 0 := by
  have h1 : ∀ᶠ p : ℕ × ℂ in doubleScalingLimit a, 1 ≤ p.1 :=
    mem_inf_of_left (mem_inf_of_left (preimage_mem_comap (Ici_mem_atTop 1)))
  have h2 : ∀ᶠ p : ℕ × ℂ in doubleScalingLimit a, (p.1 : ℂ) = a * p.2 :=
    mem_inf_of_right (mem_principal_self _)
  filter_upwards [h1, h2] with p hp1 hp2
  refine ⟨hp1, hp2, fun h0 ↦ ?_⟩
  rw [h0, mul_zero, Nat.cast_eq_zero] at hp2
  omega

/-- Along the double-scaling limit at `a`, `N / k → a`. -/
theorem tendsto_ratio_doubleScalingLimit (a : ℂ) :
    Tendsto (fun p : ℕ × ℂ ↦ (p.1 : ℂ) / p.2) (doubleScalingLimit a) (𝓝 a) := by
  refine tendsto_const_nhds.congr'
    ((ChernSimons.MelvinMortonSanity.eventually_doubleScalingLimit a).mono fun p hp ↦ ?_)
  show a = (p.1 : ℂ) / p.2
  rw [hp.2.1, mul_div_assoc, div_self hp.2.2, mul_one]

/-- The double-scaling limit at `a = 1` is the classical limit. -/
theorem doubleScalingLimit_one : doubleScalingLimit 1 = classicalLimit := by
  apply le_antisymm
  · intro s hs
    rw [classicalLimit, mem_map, mem_atTop_sets] at hs
    obtain ⟨N₀, hN₀⟩ := hs
    have h1 : ∀ᶠ p : ℕ × ℂ in doubleScalingLimit 1, N₀ ≤ p.1 :=
      mem_inf_of_left (mem_inf_of_left (preimage_mem_comap (Ici_mem_atTop N₀)))
    filter_upwards [h1, ChernSimons.MelvinMortonSanity.eventually_doubleScalingLimit 1]
      with p hp1 hp2
    have hp : p = (p.1, (p.1 : ℂ)) := by
      rw [one_mul] at hp2
      exact Prod.ext rfl hp2.2.1.symm
    rw [hp]
    exact hN₀ p.1 hp1
  · exact tendsto_inf.2 ⟨tendsto_inf.2 ⟨tendsto_comap_iff.2 tendsto_id,
      tendsto_comap_iff.2 ChernSimons.MelvinMortonSanity.tendsto_natCast_cocompact⟩,
      tendsto_principal.2 (Eventually.of_forall fun N ↦ by simp)⟩

/-- At `a = 0` no pair has `N → ∞` and `N = 0 · k`: the filter is `⊥`. -/
theorem doubleScalingLimit_zero : doubleScalingLimit 0 = ⊥ := by
  rw [← empty_mem_iff_bot]
  filter_upwards [ChernSimons.MelvinMortonSanity.eventually_doubleScalingLimit 0] with p hp
  rw [zero_mul, Nat.cast_eq_zero] at hp
  exact (by omega : False).elim

/-- For `a ≠ 0` the sequence `(N, N/a)` runs into the double-scaling limit (so it is not `⊥`). -/
theorem tendsto_doubleScalingLimit {a : ℂ} (ha : a ≠ 0) :
    Tendsto (fun N : ℕ ↦ (N, (N : ℂ) / a)) atTop (doubleScalingLimit a) := by
  refine tendsto_inf.2 ⟨tendsto_inf.2 ⟨tendsto_comap_iff.2 tendsto_id,
    tendsto_comap_iff.2 ?_⟩, tendsto_principal.2 (Eventually.of_forall fun N ↦ ?_)⟩
  · rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    simp only [Function.comp_def, norm_div, Complex.norm_natCast]
    exact tendsto_natCast_atTop_atTop.atTop_div_const (norm_pos_iff.2 ha)
  · show (N : ℂ) = a * ((N : ℂ) / a)
    field_simp

/-- Along the double-scaling limit, `log q = 2πi/k → 0` through non-zero values. -/
theorem tendsto_logq_doubleScalingLimit (a : ℂ) :
    Tendsto (fun p : ℕ × ℂ ↦ 2 * π * I / p.2) (doubleScalingLimit a) (𝓝[≠] 0) := by
  have hk : Tendsto (fun p : ℕ × ℂ ↦ p.2) (doubleScalingLimit a) (cocompact ℂ) :=
    tendsto_comap.mono_left (inf_le_left.trans inf_le_right)
  rw [← Metric.cobounded_eq_cocompact] at hk
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := (tendsto_inv₀_cobounded.comp hk).const_mul (2 * π * I)
    simpa [div_eq_mul_inv] using this
  · filter_upwards [ChernSimons.MelvinMortonSanity.eventually_doubleScalingLimit a] with p hp
    simp [hp.2.2, Real.pi_ne_zero, I_ne_zero]

/-- Along the double-scaling limit, `h = q - 1 → 0`. -/
theorem tendsto_h_doubleScalingLimit (a : ℂ) :
    Tendsto (fun p : ℕ × ℂ ↦ Complex.exp (2 * π * I / p.2) - 1) (doubleScalingLimit a) (𝓝 0) := by
  have := ((Complex.continuous_exp.tendsto 0).comp
    ((tendsto_logq_doubleScalingLimit a).mono_right nhdsWithin_le_nhds)).sub_const 1
  simpa [Function.comp_def] using this

/-- Along the double-scaling limit, eventually `h = q - 1 ≠ 0` (`h / log q → 1`). -/
theorem eventually_h_ne_zero_doubleScalingLimit (a : ℂ) :
    ∀ᶠ p : ℕ × ℂ in doubleScalingLimit a, Complex.exp (2 * π * I / p.2) - 1 ≠ 0 := by
  have hs := (Complex.hasDerivAt_exp 0).tendsto_slope_zero.comp
    (tendsto_logq_doubleScalingLimit a)
  rw [Complex.exp_zero] at hs
  filter_upwards [hs.eventually_ne one_ne_zero] with p hp h0
  apply hp
  simp [sub_eq_zero.1 h0]

/-- Along the double-scaling limit at `a`, `(N - k)h → 2πi(a - 1)` (`h = q - 1`). -/
theorem tendsto_shift_doubleScalingLimit (a : ℂ) :
    Tendsto (fun p : ℕ × ℂ ↦ ((p.1 : ℂ) - p.2) * (Complex.exp (2 * π * I / p.2) - 1))
      (doubleScalingLimit a) (𝓝 (2 * π * I * (a - 1))) := by
  have hs := (Complex.hasDerivAt_exp 0).tendsto_slope_zero.comp
    (tendsto_logq_doubleScalingLimit a)
  have := hs.const_mul (2 * π * I * (a - 1))
  rw [Complex.exp_zero, mul_one] at this
  refine this.congr'
    ((ChernSimons.MelvinMortonSanity.eventually_doubleScalingLimit a).mono fun p hp ↦ ?_)
  simp only [Function.comp_def, zero_add, smul_eq_mul]
  rw [hp.2.1]
  field_simp [hp.2.2]

/-- The trivial connection on `S³`, `G = SU(2)`: `SF = 0`, `h⁰ = dim G = 3`, `h¹ = 0`, `b₁ = 0`,
so `N_ph = 6`. -/
theorem oneLoopPhase_trivial_sphere_su2 : oneLoopPhase 0 3 0 0 3 = 6 := by
  norm_num [oneLoopPhase]

/-- Shifting the spectral flow by `4` shifts `N_ph` by `8`, leaving `e^{-iπ N_ph/4}` unchanged. -/
theorem oneLoopPhase_sf_add_four (sf : ℤ) (h0 h1 b1 d : ℕ) :
    oneLoopPhase (sf + 4) h0 h1 b1 d = oneLoopPhase sf h0 h1 b1 d + 8 := by
  unfold oneLoopPhase
  ring

/-- `Z_{SU(2)}(S³) = √(2/2) sin(π/2) = 1` at `k = 2`. -/
theorem su2SpherePartitionFunction_two : su2SpherePartitionFunction 2 = 1 := by
  unfold su2SpherePartitionFunction
  have h : (π : ℂ) / 2 = ((π / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [div_self two_ne_zero, one_cpow, one_mul, h, ← ofReal_sin, Real.sin_pi_div_two, ofReal_one]

end ChernSimons

namespace ColoredJones

/-- For real `k`, `|Ṽ_N| = |J_N| |Z(S³)| e^{-(k/2π) Re F(N/k)}`: the hyperbolic growth
`e^{k Vol/2π}` at the ratio `N/k` is stripped. -/
theorem norm_reducedColoredJones (J : ℕ → ℂ → ℂ) (F : ℂ → ℂ) (N : ℕ) (k : ℝ) :
    ‖reducedColoredJones J F (N, k)‖ = ‖J N (exp (2 * π * I / k))‖ *
      ‖ChernSimons.su2SpherePartitionFunction k‖ * Real.exp (-(k / (2 * π)) * (F (N / k)).re) := by
  have e : -((k : ℂ) / (2 * π)) = ((-(k / (2 * π)) : ℝ) : ℂ) := by push_cast; ring
  rw [reducedColoredJones, norm_mul, norm_mul, Complex.norm_exp, e, re_ofReal_mul]

/-- The dependence on the ratio: along the double-scaling limit at `a`,
`|Ṽ| = |J| |Z(S³)| exp(-Re((k/2π) F(a)))`, the exponent stripped is `F` at `a`. -/
theorem norm_reducedColoredJones_doubleScalingLimit (J : ℕ → ℂ → ℂ) (F : ℂ → ℂ) (a : ℂ) :
    ∀ᶠ p : ℕ × ℂ in ChernSimons.doubleScalingLimit a, ‖reducedColoredJones J F p‖ =
      ‖J p.1 (exp (2 * π * I / p.2))‖ * ‖ChernSimons.su2SpherePartitionFunction p.2‖ *
        Real.exp (-(p.2 / (2 * π) * F a).re) := by
  filter_upwards [ChernSimons.MelvinMortonSanity.eventually_doubleScalingLimit a] with p hp
  have ha : (p.1 : ℂ) / p.2 = a := by rw [hp.2.1, mul_div_assoc, div_self hp.2.2, mul_one]
  rw [reducedColoredJones, ha, norm_mul, norm_mul, Complex.norm_exp, neg_mul, neg_re]

/-- Degenerate case `F = 0` (no exponential growth to strip): `Ṽ_N = J_N(K, q) · Z(S³)`. -/
theorem reducedColoredJones_zero (J : ℕ → ℂ → ℂ) (p : ℕ × ℂ) :
    reducedColoredJones J (fun _ ↦ 0) p =
      J p.1 (exp (2 * π * I / p.2)) * ChernSimons.su2SpherePartitionFunction p.2 := by
  simp [reducedColoredJones]

/-- The constant function `1` has the expansion `D̃_{0,0} = 1`, all other `D̃_{m,n} = 0`. -/
theorem isHyperbolicMelvinMortonExpansion_one :
    IsHyperbolicMelvinMortonExpansion (fun _ ↦ 1) (fun m n ↦ if m = 0 ∧ n = 0 then 1 else 0) := by
  refine ⟨fun m n h ↦ by simp; omega, Set.univ, univ_mem,
    fun a _ _ ↦ ⟨fun j ↦ Eventually.of_forall fun v ↦
      summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_, fun J ↦ ?_⟩⟩
  · simp at hm; simp [hm]
  · have ht : ∀ (j : ℕ) (v : ℂ), (∑' m : ℕ, (if m = 0 ∧ m + j = 0 then (1 : ℂ) else 0) *
        v ^ m) = if j = 0 then 1 else 0 := by
      intro j v
      rw [tsum_eq_single 0 fun m hm ↦ by simp [hm]]
      by_cases hj : j = 0 <;> simp [hj]
    simp only [ht, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range]
    simp

/-- `2πi + (N - k)h`, `h = q - 1` (not `Nh`: `Nh = 2πi · h/log(1+h) + (N - k)h`), has the
expansion `D̃_{0,0} = 2πi`, `D̃_{1,1} = 1` (`f_0(v) = 2πi + v` at `v = (N - k)h`). -/
theorem isHyperbolicMelvinMortonExpansion_nh :
    IsHyperbolicMelvinMortonExpansion
      (fun p ↦ 2 * π * I + (p.1 - p.2) * (Complex.exp (2 * π * I / p.2) - 1))
      (fun m n ↦ if m = 0 ∧ n = 0 then 2 * π * I else if m = 1 ∧ n = 1 then 1 else 0) := by
  refine ⟨fun m n h ↦ by dsimp only; rw [if_neg (by omega), if_neg (by omega)], Set.univ, univ_mem,
    fun a _ _ ↦ ⟨fun j ↦ Eventually.of_forall fun v ↦
      summable_of_ne_finset_zero (s := {0, 1}) fun m hm ↦ ?_, fun J ↦ ?_⟩⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    dsimp only
    rw [if_neg (by omega), if_neg (by omega), zero_mul]
  · have ht : ∀ (j : ℕ) (v : ℂ), (∑' m : ℕ, (if m = 0 ∧ m + j = 0 then 2 * π * I else
        if m = 1 ∧ m + j = 1 then (1 : ℂ) else 0) * v ^ m) =
          if j = 0 then 2 * π * I + v else 0 := by
      intro j v
      rw [tsum_eq_sum (s := {0, 1}) fun m hm ↦ ?_]
      · by_cases hj : j = 0 <;> simp [hj]
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        rw [if_neg (by omega), if_neg (by omega), zero_mul]
    simp only [ht, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_range, pow_zero, one_mul]
    simp only [show 0 < J + 1 by omega, if_true, sub_self]
    exact Asymptotics.isLittleO_zero _ _

/-- `h = q - 1` itself has the expansion `D̃_{0,1} = 1`, all other `D̃_{m,n} = 0`: the powers are
of `q - 1`. (In powers of `log q` the same `V` would need `D̃_{0,n} = 1/n!` for every `n`.) -/
theorem isHyperbolicMelvinMortonExpansion_q_sub_one :
    IsHyperbolicMelvinMortonExpansion (fun p ↦ Complex.exp (2 * π * I / p.2) - 1)
      (fun m n ↦ if m = 0 ∧ n = 1 then 1 else 0) := by
  refine ⟨fun m n h ↦ if_neg (by omega), Set.univ, univ_mem,
    fun a _ _ ↦ ⟨fun j ↦ Eventually.of_forall fun v ↦
      summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_, fun J ↦ ?_⟩⟩
  · rw [Finset.mem_singleton] at hm
    dsimp only
    rw [if_neg (by omega), zero_mul]
  · have ht : ∀ (j : ℕ) (v : ℂ), (∑' m : ℕ, (if m = 0 ∧ m + j = 1 then (1 : ℂ) else 0) *
        v ^ m) = if j = 1 then 1 else 0 := by
      intro j v
      rw [tsum_eq_single 0 fun m hm ↦ by simp [hm]]
      by_cases hj : j = 1 <;> simp [hj]
    simp only [ht, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range]
    rcases Nat.eq_zero_or_pos J with rfl | hJ
    · simp only [zero_add, lt_irrefl, if_false, sub_zero, pow_zero]
      rw [Asymptotics.isLittleO_one_iff]
      exact ChernSimons.tendsto_h_doubleScalingLimit a
    · simp only [show 1 < J + 1 by omega, if_true, pow_one, sub_self]
      exact Asymptotics.isLittleO_zero _ _

/-- A witness whose coefficient function has a finite radius of convergence:
`Ṽ = 1/(1 - (N - k)h)`, `h = q - 1`, has `D̃_{m,m} = 1`, so `f_0(v) = Σ_m v^m = 1/(1 - v)` has
radius `1`. (Centred at `Nh = 0`, the same series would have to converge at `|2πia| > 1` for `a`
near `1`.) -/
theorem isHyperbolicMelvinMortonExpansion_geometric :
    IsHyperbolicMelvinMortonExpansion
      (fun p ↦ (1 - (p.1 - p.2) * (Complex.exp (2 * π * I / p.2) - 1))⁻¹)
      (fun m n ↦ if m = n then 1 else 0) := by
  have hpi : (0 : ℝ) < 2 * π := by positivity
  refine ⟨fun m n h ↦ if_neg (by omega), Metric.ball 1 (1 / (2 * π)),
    Metric.ball_mem_nhds _ (by positivity), fun a ha _ ↦ ?_⟩
  have hv : ‖2 * π * I * (a - 1)‖ < 1 := by
    rw [Metric.mem_ball, dist_eq] at ha
    have e : ‖2 * π * I * (a - 1)‖ = 2 * π * ‖a - 1‖ := by
      simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [e]
    calc 2 * π * ‖a - 1‖ < 2 * π * (1 / (2 * π)) := mul_lt_mul_of_pos_left ha hpi
      _ = 1 := by field_simp
  have hD : ∀ m j : ℕ, (if m = m + j then (1 : ℂ) else 0) = if j = 0 then 1 else 0 := by
    intro m j
    by_cases hj : j = 0 <;> simp [hj]
  have hnb : {v : ℂ | ‖v‖ < 1} ∈ 𝓝 (2 * π * I * (a - 1)) :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds hv
  have ht : ∀ (j : ℕ) (v : ℂ), ‖v‖ < 1 → (∑' m : ℕ, (if m = m + j then (1 : ℂ) else 0) * v ^ m) =
      if j = 0 then (1 - v)⁻¹ else 0 := by
    intro j v hv
    by_cases hj : j = 0
    · simpa [hD, hj] using tsum_geometric_of_norm_lt_one hv
    · simp [hj]
  refine ⟨fun j ↦ Filter.mem_of_superset hnb fun v (hv : ‖v‖ < 1) ↦ ?_, fun J ↦ ?_⟩
  · by_cases hj : j = 0
    · simpa [hD, hj] using summable_geometric_of_norm_lt_one hv
    · simp [hj]
  · refine (Asymptotics.isLittleO_zero
      (fun p : ℕ × ℂ ↦ (Complex.exp (2 * π * I / p.2) - 1) ^ J) _).congr'
      (((ChernSimons.tendsto_shift_doubleScalingLimit a).eventually hnb).mono fun p hp ↦ ?_)
      EventuallyEq.rfl
    have ht' := fun j ↦ ht j _ hp
    simp only [ht', mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_range, pow_zero, one_mul]
    simp only [show 0 < J + 1 by omega, if_true, sub_self]

/-- Non-instance: `1` has no expansion with all `D̃_{m,n} = 0`. -/
theorem not_isHyperbolicMelvinMortonExpansion_one_zero :
    ¬ IsHyperbolicMelvinMortonExpansion (fun _ ↦ 1) (fun _ _ ↦ 0) := by
  rintro ⟨-, U, hU, h⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨b, hbU, hbim⟩ : ∃ b ∈ U, b.im ≠ 0 := by
    refine ⟨1 + (ε / 2 : ℝ) * I, hball ?_, by simp; positivity⟩
    rw [Metric.mem_ball, dist_eq, add_sub_cancel_left, norm_mul, norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have hb0 : b ≠ 0 := fun h0 ↦ hbim (by simp [h0])
  have hbq : b ∉ Set.range ((↑) : ℚ → ℂ) := by
    rintro ⟨r, rfl⟩
    exact hbim (by simp)
  have hJ := (h b hbU hbq).2 0
  have := (ChernSimons.tendsto_doubleScalingLimit hb0).neBot
  simp only [zero_mul, tsum_zero, mul_zero, Finset.sum_const_zero, sub_zero, pow_zero] at hJ
  rw [Asymptotics.isLittleO_one_iff] at hJ
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hJ)

/-- A power series summable on a neighbourhood of `v` is continuous at `v`. -/
theorem MelvinMortonSanity.continuousAt_tsum_pow {c : ℕ → ℂ} {v : ℂ}
    (h : ∀ᶠ w in 𝓝 v, Summable fun m ↦ c m * w ^ m) :
    ContinuousAt (fun w ↦ ∑' m, c m * w ^ m) v := by
  set p := FormalMultilinearSeries.ofScalars ℂ c
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 h
  obtain ⟨w, hw, hvw⟩ : ∃ w : ℂ, Summable (fun m ↦ c m * w ^ m) ∧ ‖v‖ < ‖w‖ := by
    by_cases hv : v = 0
    · refine ⟨((ε / 2 : ℝ) : ℂ), hb ?_, ?_⟩
      · rw [hv, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        linarith
      · rw [hv, norm_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        positivity
    · have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
      refine ⟨v * ((1 + ε / (2 * ‖v‖) : ℝ) : ℂ), hb ?_, ?_⟩
      · rw [dist_eq, show v * ((1 + ε / (2 * ‖v‖) : ℝ) : ℂ) - v = v * ((ε / (2 * ‖v‖) : ℝ) : ℂ) by
          push_cast; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity)]
        field_simp
        linarith
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        have : 0 < ‖v‖ * (ε / (2 * ‖v‖)) := by positivity
        nlinarith
  have hr : ((‖w‖₊ : NNReal) : ENNReal) ≤ p.radius := by
    refine p.le_radius_of_tendsto (l := 0) ?_
    have := hw.tendsto_atTop_zero.norm
    rw [norm_zero] at this
    refine this.congr fun n ↦ ?_
    simp [p]
  have hvr : v ∈ Metric.eball (0 : ℂ) p.radius := by
    refine lt_of_lt_of_le ?_ hr
    rw [edist_zero_right]
    exact_mod_cast hvw
  have hpos : 0 < p.radius := lt_of_le_of_lt zero_le hvr
  have hc := ((p.hasFPowerSeriesOnBall hpos).continuousOn).continuousAt
    (Metric.isOpen_eball.mem_nhds hvr)
  refine hc.congr (Eventually.of_forall fun x ↦ ?_)
  change FormalMultilinearSeries.ofScalarsSum c x = _
  rw [FormalMultilinearSeries.ofScalars_sum_eq]
  simp [smul_eq_mul]

/-- Step 1: if `D` and `D'` agree on the lines `j < J`, the values `f_J(2πi(a - 1))` agree at each
admissible `a ≠ 0` (divide the difference of the `o(h^J)` conditions by `h^J`, and let
`(N - k)h → 2πi(a - 1)`). -/
theorem MelvinMortonSanity.tsum_eq_of_isLittleO {V : ℕ × ℂ → ℂ} {a : ℂ} (ha : a ≠ 0)
    {D D' : ℕ → ℕ → ℂ} {J : ℕ} (hlow : ∀ j < J, ∀ m, D m (m + j) = D' m (m + j))
    (hf : (fun p : ℕ × ℂ ↦ V p - ∑ j ∈ Finset.range (J + 1),
          (Complex.exp (2 * π * I / p.2) - 1) ^ j *
            ∑' m, D m (m + j) * ((p.1 - p.2) * (Complex.exp (2 * π * I / p.2) - 1)) ^ m)
        =o[ChernSimons.doubleScalingLimit a] fun p ↦ (Complex.exp (2 * π * I / p.2) - 1) ^ J)
    (hg : (fun p : ℕ × ℂ ↦ V p - ∑ j ∈ Finset.range (J + 1),
          (Complex.exp (2 * π * I / p.2) - 1) ^ j *
            ∑' m, D' m (m + j) * ((p.1 - p.2) * (Complex.exp (2 * π * I / p.2) - 1)) ^ m)
        =o[ChernSimons.doubleScalingLimit a] fun p ↦ (Complex.exp (2 * π * I / p.2) - 1) ^ J)
    (hs : ∀ᶠ v in 𝓝 (2 * π * I * (a - 1)), Summable fun m ↦ D m (m + J) * v ^ m)
    (hs' : ∀ᶠ v in 𝓝 (2 * π * I * (a - 1)), Summable fun m ↦ D' m (m + J) * v ^ m) :
    ∑' m, D m (m + J) * (2 * π * I * (a - 1)) ^ m =
      ∑' m, D' m (m + J) * (2 * π * I * (a - 1)) ^ m := by
  have hne := (ChernSimons.tendsto_doubleScalingLimit ha).neBot
  set F : ℂ → ℂ := fun v ↦ ∑' m, D m (m + J) * v ^ m with hF
  set G : ℂ → ℂ := fun v ↦ ∑' m, D' m (m + J) * v ^ m with hG
  have e : ∀ p : ℕ × ℂ, (V p - ∑ j ∈ Finset.range (J + 1),
      (Complex.exp (2 * π * I / p.2) - 1) ^ j *
        ∑' m, D' m (m + j) * ((p.1 - p.2) * (Complex.exp (2 * π * I / p.2) - 1)) ^ m) -
      (V p - ∑ j ∈ Finset.range (J + 1), (Complex.exp (2 * π * I / p.2) - 1) ^ j *
        ∑' m, D m (m + j) * ((p.1 - p.2) * (Complex.exp (2 * π * I / p.2) - 1)) ^ m) =
      (F (((p.1 : ℂ) - p.2) * (Complex.exp (2 * π * I / p.2) - 1)) -
        G (((p.1 : ℂ) - p.2) * (Complex.exp (2 * π * I / p.2) - 1))) *
        (Complex.exp (2 * π * I / p.2) - 1) ^ J := by
    intro p
    have hsum : ∑ j ∈ Finset.range J, (Complex.exp (2 * π * I / p.2) - 1) ^ j *
        ∑' m, D m (m + j) * ((p.1 - p.2) * (Complex.exp (2 * π * I / p.2) - 1)) ^ m =
        ∑ j ∈ Finset.range J, (Complex.exp (2 * π * I / p.2) - 1) ^ j *
        ∑' m, D' m (m + j) * ((p.1 - p.2) * (Complex.exp (2 * π * I / p.2) - 1)) ^ m :=
      Finset.sum_congr rfl fun j hj ↦ by simp_rw [hlow j (Finset.mem_range.1 hj)]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hsum, hF, hG]
    ring
  have hlim : Tendsto (fun p : ℕ × ℂ ↦ F (((p.1 : ℂ) - p.2) * (Complex.exp (2 * π * I / p.2) - 1)) -
      G (((p.1 : ℂ) - p.2) * (Complex.exp (2 * π * I / p.2) - 1)))
      (ChernSimons.doubleScalingLimit a) (𝓝 0) := by
    have := (hg.sub hf).tendsto_div_nhds_zero
    refine this.congr' ?_
    filter_upwards [ChernSimons.eventually_h_ne_zero_doubleScalingLimit a] with p hp
    rw [e p, mul_div_assoc, div_self (pow_ne_zero _ hp), mul_one]
  have hcont := ((ColoredJones.MelvinMortonSanity.continuousAt_tsum_pow hs).sub
    (ColoredJones.MelvinMortonSanity.continuousAt_tsum_pow hs')).tendsto.comp
    (ChernSimons.tendsto_shift_doubleScalingLimit a)
  exact sub_eq_zero.1 (tendsto_nhds_unique hcont hlim)

/-- Step 2: a power series `Σ b_m v^m` vanishing at `v = 2πi(a - 1)` for every non-real `a` near
`1` has `b = 0` (identity theorem at `v = 0`, where the zeros `v = -2πt`, `a = 1 + ti`,
accumulate). -/
theorem MelvinMortonSanity.eq_zero_of_tsum_eq_zero {b : ℕ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ a ∈ Metric.ball (1 : ℂ) ε, a.im ≠ 0 →
      Summable (fun m ↦ b m * (2 * π * I * (a - 1)) ^ m) ∧
        ∑' m, b m * (2 * π * I * (a - 1)) ^ m = 0) :
    b = 0 := by
  set p := FormalMultilinearSeries.ofScalars ℂ b
  set a₀ : ℂ := 1 + (ε / 2 : ℝ) * I
  have ha₀ : a₀ ∈ Metric.ball (1 : ℂ) ε := by
    rw [Metric.mem_ball, dist_eq, add_sub_cancel_left, norm_mul, norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have ha₀im : a₀.im ≠ 0 := by simp [a₀]; positivity
  set u₀ : ℂ := 2 * π * I * (a₀ - 1)
  have hr : ((‖u₀‖₊ : NNReal) : ENNReal) ≤ p.radius := by
    refine p.le_radius_of_tendsto (l := 0) ?_
    have := (h a₀ ha₀ ha₀im).1.tendsto_atTop_zero.norm
    rw [norm_zero] at this
    refine this.congr fun n ↦ ?_
    simp [p, u₀]
  have hpos : 0 < p.radius := by
    refine lt_of_lt_of_le ?_ hr
    have hu₀ : u₀ ≠ 0 := by
      simp [u₀, a₀, Real.pi_ne_zero, hε.ne', I_ne_zero]
    have : (0 : ℝ) < ‖u₀‖ := norm_pos_iff.2 hu₀
    exact_mod_cast this
  have hF := p.hasFPowerSeriesOnBall hpos
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), p.sum z = 0 := by
    set φ : ℝ → ℂ := fun t ↦ 2 * π * I * ((1 + t * I) - 1)
    have hφ : Tendsto φ (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Continuous φ := by fun_prop
        simpa [φ] using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      · refine eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) ↦ ?_
        simp only [φ, Set.mem_compl_iff, Set.mem_singleton_iff, add_sub_cancel_left]
        intro he
        simp [Real.pi_ne_zero, ht] at he
    refine hφ.frequently (Eventually.frequently ?_)
    have hsmall : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| < ε :=
      nhdsWithin_le_nhds ((continuous_abs.tendsto 0).eventually
        (gt_mem_nhds (by simpa using hε)))
    filter_upwards [hsmall, self_mem_nhdsWithin] with t ht (ht0 : t ≠ 0)
    have ha : (1 + t * I : ℂ) ∈ Metric.ball (1 : ℂ) ε := by
      rwa [Metric.mem_ball, dist_eq, add_sub_cancel_left, norm_mul, norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
    have him : (1 + t * I : ℂ).im ≠ 0 := by simpa using ht0
    change FormalMultilinearSeries.ofScalarsSum b (φ t) = 0
    rw [FormalMultilinearSeries.ofScalars_sum_eq]
    simpa [φ, smul_eq_mul] using (h _ ha him).2
  have hp0 := hF.hasFPowerSeriesAt.eq_zero_of_eventually
    (hF.analyticAt.frequently_zero_iff_eventually_zero.1 hfreq)
  funext n
  exact (FormalMultilinearSeries.ofScalars_eq_zero ℂ n).1 (congrArg (fun q ↦ q n) hp0)

/-- Uniqueness: `V` determines its Melvin–Morton coefficients `D̃`. Two witnesses share a
neighbourhood of `1`; line by line, the values `f_j(2πi(a - 1))` agree (compare the `o(h^j)`
conditions), and `f_j - f'_j` is a power series vanishing at `2πi(a - 1)` for all non-real `a`
near `1`. -/
theorem isHyperbolicMelvinMortonExpansion_unique {V : ℕ × ℂ → ℂ} {D D' : ℕ → ℕ → ℂ}
    (h : IsHyperbolicMelvinMortonExpansion V D) (h' : IsHyperbolicMelvinMortonExpansion V D') :
    D = D' := by
  obtain ⟨h0, U, hU, hV⟩ := h
  obtain ⟨h0', U', hU', hV'⟩ := h'
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hU hU')
  have key : ∀ j, (fun m ↦ D m (m + j) - D' m (m + j)) = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    refine ColoredJones.MelvinMortonSanity.eq_zero_of_tsum_eq_zero hε fun a ha him ↦ ?_
    have hq : a ∉ Set.range ((↑) : ℚ → ℂ) := by
      rintro ⟨r, rfl⟩
      exact him (by simp)
    have ha0 : a ≠ 0 := fun h0 ↦ him (by simp [h0])
    obtain ⟨hs, ho⟩ := hV a (hball ha).1 hq
    obtain ⟨hs', ho'⟩ := hV' a (hball ha).2 hq
    have he := ColoredJones.MelvinMortonSanity.tsum_eq_of_isLittleO ha0
      (fun i hi m ↦ sub_eq_zero.1 (congrFun (ih i hi) m)) (ho j) (ho' j) (hs j) (hs' j)
    refine ⟨by simpa [sub_mul] using (hs j).self_of_nhds.sub (hs' j).self_of_nhds, ?_⟩
    simp only [sub_mul]
    rw [(hs j).self_of_nhds.tsum_sub (hs' j).self_of_nhds, he, sub_self]
  funext m n
  by_cases hmn : n < m
  · rw [h0 m n hmn, h0' m n hmn]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hmn)
    exact sub_eq_zero.1 (congrFun (key j) m)

/-- The input `J = 0`, admitted by `reducedColoredJones`, at which `Ṽ` vanishes for every `F`
and every `(N, k)`. The source's `J` is a knot's coloured Jones polynomial, and every knot has
`J₁ = [1] = 1` at every `q` (6.2).
See more: gukov-a-polynomial, Eqs. (6.2) and (6.28).
Catalogue: qt-def-reduced-colored-jones-polynomial. -/
def jonesZero :
    {J : ℕ → ℂ → ℂ // ∀ (F : ℂ → ℂ) (p : ℕ × ℂ), reducedColoredJones J F p = 0} :=
  ⟨fun _ _ ↦ 0, fun F p ↦ by simp [reducedColoredJones]⟩

/-- The input `jonesZero` lies outside the source's class: its colour-`1` value at `q = 1` is
`0`, not `[1] = 1`.
Catalogue: qt-def-reduced-colored-jones-polynomial. -/
theorem jonesZero_one_ne : ¬ (jonesZero.1 1 1 = 1) := by
  change ¬ ((0 : ℂ) = 1)
  exact zero_ne_one


end ColoredJones

namespace ChernSimons

/-- Along the classical limit the colour `N` tends to infinity and the level minus the colour,
`k - N`, tends to `0`.
Catalogue: qt-con-classical-limit-of-the-chern-simons-witten-invariant-underly. -/
theorem tendsto_colour_levelShift_classicalLimit :
    Tendsto (fun p : ℕ × ℂ ↦ (p.1, p.2 - p.1)) classicalLimit (atTop ×ˢ 𝓝 0) := by
  rw [classicalLimit, tendsto_map'_iff]
  show Tendsto (fun N : ℕ ↦ (N, (N : ℂ) - N)) atTop (atTop ×ˢ 𝓝 0)
  simp only [sub_self]
  exact tendsto_id.prodMk tendsto_const_nhds

/-- The classical limit is not the empty filter, and along it `q = e^{2πi/k}` is eventually an
`N`-th root of unity other than `1`: `q^N = 1` and `q ≠ 1`.
Catalogue: qt-con-classical-limit-of-the-chern-simons-witten-invariant-underly. -/
theorem neBot_rootOfUnity_classicalLimit :
    classicalLimit.NeBot ∧ ∀ᶠ p : ℕ × ℂ in classicalLimit,
      Complex.exp (2 * π * I / p.2) ^ p.1 = 1 ∧ Complex.exp (2 * π * I / p.2) ≠ 1 := by
  refine ⟨?_, ?_⟩
  · rw [classicalLimit]
    infer_instance
  · rw [classicalLimit, eventually_map]
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have hmul : (N : ℂ) * (2 * π * I / N) = 2 * π * I := by field_simp
    refine ⟨?_, fun h ↦ ?_⟩
    · rw [← Complex.exp_nat_mul, hmul, Complex.exp_two_pi_mul_I]
    · obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
      have h1 : ((n * N : ℤ) : ℂ) = 1 := by
        push_cast
        apply mul_right_cancel₀ h2
        have := congrArg (· * (N : ℂ)) hn
        simp only [div_mul_cancel₀ _ hN0] at this
        linear_combination -this
      have h1' : n * (N : ℤ) = 1 := by exact_mod_cast h1
      have h3 := congrArg Int.natAbs h1'
      rw [Int.natAbs_mul, Int.natAbs_natCast] at h3
      have h4 := (mul_eq_one.1 h3).2
      omega

/-- The source's special value `a = 1`: the double-scaling limit there is the classical limit
(5.9) of the original volume conjecture, and it is a proper filter (not `⊥`).
See more: gukov-a-polynomial, Eqs. (5.9) and (5.11), p. 40.
Catalogue: qt-con-double-scaling-limit-for-the-generalized-volume-conjecture. -/
theorem doubleScalingLimit_one_model :
    doubleScalingLimit 1 = classicalLimit ∧ (doubleScalingLimit 1).NeBot :=
  ⟨doubleScalingLimit_one, (tendsto_doubleScalingLimit one_ne_zero).neBot⟩

end ChernSimons
