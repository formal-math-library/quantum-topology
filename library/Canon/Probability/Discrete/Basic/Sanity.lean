import Canon.Probability.Discrete.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Data.EReal.Operations

open scoped ENNReal

noncomputable section

namespace ProbabilityDiscreteBasicSanity

open PMF

instance : Infinite ℕ+ := Infinite.of_injective Nat.succPNat Nat.succPNat_injective

/-- Test of `nt-def-geometric-distribution` in `[0, ∞]`: the geometric distribution gives `k ≥ 1`
the probability `q^{k-1} p`, with `q = σ p = 1 - p` the failure probability.
Catalogue: nt-def-geometric-distribution. -/
theorem geometric_apply (p : unitInterval) (hp : p ≠ 0) (k : ℕ+) :
    geometric p hp k = (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) ^ ((k : ℕ) - 1) *
      (unitInterval.toNNReal p : ℝ≥0∞) := rfl

/-- The geometric distribution gives `k ≥ 1` the
probability `q^{k-1} p`, `q = 1 - p`.
Catalogue: nt-def-geometric-distribution. -/
theorem geometric_toReal (p : unitInterval) (hp : p ≠ 0) (k : ℕ+) :
    (geometric p hp k).toReal = (1 - (p : ℝ)) ^ ((k : ℕ) - 1) * p := by
  rw [geometric_apply, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal,
    ENNReal.coe_toReal, unitInterval.coe_toNNReal, unitInterval.coe_toNNReal,
    unitInterval.coe_symm_eq]

/-- `Σ_{k=1}^∞ q^{k-1} p = 1`, read off the
distribution.
Catalogue: nt-def-geometric-distribution. -/
theorem geometric_hasSum (p : unitInterval) (hp : p ≠ 0) :
    HasSum (fun k : ℕ+ => (1 - (p : ℝ)) ^ ((k : ℕ) - 1) * p) 1 := by
  have hs : Summable fun k => (geometric p hp k).toReal :=
    ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
  have ht : ∑' k, (geometric p hp k).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun k => PMF.apply_ne_top _ k), PMF.tsum_coe,
      ENNReal.toReal_one]
  have := hs.hasSum
  rw [ht] at this
  simpa only [geometric_toReal] using this

/-- Degenerate case of `nt-def-geometric-distribution`: with `p = 1` the first trial succeeds, so
the distribution is the point mass at `k = 1`.
Catalogue: nt-def-geometric-distribution. -/
theorem geometric_one (h : (1 : unitInterval) ≠ 0) : geometric 1 h = PMF.pure 1 := by
  ext k
  rw [geometric_apply, PMF.pure_apply, unitInterval.symm_one, unitInterval.toNNReal_zero,
    unitInterval.toNNReal_one, ENNReal.coe_zero, ENNReal.coe_one, mul_one]
  by_cases hk : k = 1
  · subst hk; simp
  · have : (k : ℕ) - 1 ≠ 0 := by
      have h1 : (k : ℕ) ≠ 1 := fun h' => hk (PNat.coe_eq_one_iff.1 h')
      have := k.pos
      omega
    rw [if_neg hk, zero_pow this]

/-- The parameter `p = 1/2`. -/
def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

lemma half_ne_zero : half ≠ 0 := fun h => by
  have := congrArg Subtype.val h
  norm_num [half] at this

/-- The geometric distribution with `p = 1/2`: `P(k) = 2^{-k}`. -/
abbrev G : PMF ℕ+ := geometric half half_ne_zero

lemma G_apply (k : ℕ+) : G k = ENNReal.ofReal ((1 / 2 : ℝ) ^ (k : ℕ)) := by
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top G k), geometric_toReal]
  congr 1
  have : ((half : unitInterval) : ℝ) = 1 / 2 := rfl
  have hk : (k : ℕ) = (k : ℕ) - 1 + 1 := by have := k.pos; omega
  conv_rhs => rw [hk]
  rw [this, pow_succ]
  norm_num

lemma lexpectation_G {X : ℕ+ → ℝ} (hX : ∀ k, 0 ≤ X k) :
    G.lexpectation X = ∑' k, ENNReal.ofReal (X k * (1 / 2 : ℝ) ^ (k : ℕ)) := by
  unfold lexpectation
  congr 1
  funext k
  rw [G_apply, ENNReal.ofReal_mul (hX k)]

lemma lexpectation_G_eq_top {X : ℕ+ → ℝ} (hX : ∀ k, 0 ≤ X k) (e : ℕ → ℕ+)
    (he : Function.Injective e) (h : ∀ n, 1 ≤ X (e n) * (1 / 2 : ℝ) ^ (e n : ℕ)) :
    G.lexpectation X = ∞ := by
  rw [lexpectation_G hX, eq_top_iff]
  calc ∞ = ∑' _ : ℕ, (1 : ℝ≥0∞) := (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
    _ ≤ ∑' n, ENNReal.ofReal (X (e n) * (1 / 2 : ℝ) ^ (e n : ℕ)) :=
      ENNReal.tsum_le_tsum fun n => ENNReal.one_le_ofReal.2 (h n)
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective he
      (fun k => ENNReal.ofReal (X k * (1 / 2 : ℝ) ^ (k : ℕ)))

lemma summable_three_quarters : Summable fun k : ℕ+ => ((3 : ℝ) / 4) ^ (k : ℕ) :=
  summable_pnat_iff_summable_succ (f := fun n : ℕ => ((3 : ℝ) / 4) ^ n) |>.2
    ((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by norm_num) (by norm_num)))

lemma tsum_three_quarters : ∑' k : ℕ+, ((3 : ℝ) / 4) ^ (k : ℕ) = 3 := by
  rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => ((3 : ℝ) / 4) ^ n)]
  simp only [pow_succ]
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

lemma three_halves_mul (k : ℕ+) :
    ((3 : ℝ) / 2) ^ (k : ℕ) * (1 / 2 : ℝ) ^ (k : ℕ) = ((3 : ℝ) / 4) ^ (k : ℕ) := by
  rw [← mul_pow]; norm_num

/-- Degenerate case of `nt-def-expectation-of-a-random-variable-over-a-countable-sample-spa`:
a constant `c` has expectation `max(c, 0)`; so `E[c] = c` for `c ≥ 0` (the weights sum to `1`),
and `E[-1] = 0` (the non-negative expectation sees only the positive part).
Catalogue: nt-def-expectation-of-a-random-variable-over-a-countable-sample-spa. -/
theorem lexpectation_const {Ω : Type*} (P : PMF Ω) (c : ℝ) :
    P.lexpectation (fun _ => c) = ENNReal.ofReal c ∧ P.lexpectation (fun _ => -1) = 0 := by
  have h : ∀ a : ℝ, P.lexpectation (fun _ => a) = ENNReal.ofReal a := fun a => by
    rw [lexpectation, ENNReal.tsum_mul_left, P.tsum_coe, mul_one]
  exact ⟨h c, by rw [h]; exact ENNReal.ofReal_of_nonpos (by norm_num)⟩

/-- Agreement of `nt-def-expectation-of-a-random-variable-over-a-countable-sample-spa` with the
finite case: on a finite sample space every real random variable has finite expectation, and the
sum of its series is the expectation `PMF.expectation` of §8.4.
Catalogue: nt-def-expectation-of-a-random-variable-over-a-countable-sample-spa. -/
theorem seriesExpectation_fintype {Ω : Type*} [Fintype Ω] (P : PMF Ω) (X : Ω → ℝ) :
    P.HasFiniteExpectation X ∧ P.seriesExpectation X = P.expectation X :=
  ⟨(Summable.of_finite : Summable _), tsum_fintype (L := .unconditional _) _⟩

/-- Non-instance of finite expectation
(`nt-def-expectation-of-a-random-variable-over-a-countable-sample-spa`): under `P(k) = 2^{-k}`,
`X(k) = 2^k` has `X(k) P(k) = 1`, so `E[X] = ∞` and `X` does not have finite expectation.
Catalogue: nt-def-expectation-of-a-random-variable-over-a-countable-sample-spa. -/
theorem two_pow_not_finite :
    ¬ G.HasFiniteExpectation (fun k => (2 : ℝ) ^ (k : ℕ)) ∧
      G.lexpectation (fun k => (2 : ℝ) ^ (k : ℕ)) = ∞ := by
  have h1 : ∀ k : ℕ+, (2 : ℝ) ^ (k : ℕ) * (1 / 2 : ℝ) ^ (k : ℕ) = 1 := fun k => by
    rw [← mul_pow]; norm_num
  refine ⟨fun hfin => ?_, lexpectation_G_eq_top (fun k => by positivity) Nat.succPNat
    Nat.succPNat_injective fun n => (h1 _).ge⟩
  have hs : Summable fun _ : ℕ+ => (1 : ℝ) := by
    refine (absolutelySummable_iff_summable_abs.1 hfin).congr fun k => ?_
    rw [G_apply, ENNReal.toReal_ofReal (by positivity), h1, abs_one]
  exact one_ne_zero (summable_const_iff (1 : ℝ) |>.1 hs)

/-- Test of `nt-def-expectation-of-a-random-variable-over-a-countable-sample-spa` (Example 8.47,
on a geometric distribution): under `P(k) = 2^{-k}`, `X(k) = (3/2)^k` has finite expectation
`E[X] = Σ_{k ≥ 1} (3/4)^k = 3`, while `E[X²] = Σ_{k ≥ 1} (9/8)^k = ∞`.
Catalogue: nt-def-expectation-of-a-random-variable-over-a-countable-sample-spa. -/
theorem three_halves_finite :
    G.HasFiniteExpectation (fun k => ((3 : ℝ) / 2) ^ (k : ℕ)) ∧
      G.seriesExpectation (fun k => ((3 : ℝ) / 2) ^ (k : ℕ)) = 3 ∧
      G.lexpectation (fun k => ((3 : ℝ) / 2) ^ (k : ℕ)) = ENNReal.ofReal 3 ∧
      G.lexpectation (fun k => (((3 : ℝ) / 2) ^ (k : ℕ)) ^ 2) = ∞ := by
  have hterm : ∀ k : ℕ+, ((3 : ℝ) / 2) ^ (k : ℕ) * (G k).toReal = ((3 : ℝ) / 4) ^ (k : ℕ) :=
    fun k => by rw [G_apply, ENNReal.toReal_ofReal (by positivity), three_halves_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine absolutelySummable_iff_summable_abs.2 (summable_three_quarters.congr fun k => ?_)
    rw [hterm, abs_of_nonneg (by positivity)]
  · rw [seriesExpectation]
    simp only [hterm]
    exact tsum_three_quarters
  · rw [lexpectation_G (fun k => by positivity)]
    simp only [three_halves_mul]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) summable_three_quarters,
      tsum_three_quarters]
  · refine lexpectation_G_eq_top (fun k => by positivity) Nat.succPNat Nat.succPNat_injective
      fun n => ?_
    rw [← pow_mul, mul_comm _ 2, pow_mul, ← mul_pow]
    exact one_le_pow₀ (by norm_num)

/-- Characterisation instance for
`nt-def-expectation-of-a-general-possibly-infinite-possibly-non-exis`: a non-negative random
variable always has an expectation, its non-negative expectation `E[X] ∈ [0, ∞]` (`X⁻ = 0`).
Catalogue: nt-def-expectation-of-a-general-possibly-infinite-possibly-non-exis. -/
theorem generalExpectation_of_nonneg {Ω : Type*} (P : PMF Ω) {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω) :
    P.generalExpectation X = some (P.lexpectation X : EReal) := by
  have h1 : X⁺ = X := funext fun ω => by rw [Pi.posPart_apply]; exact posPart_eq_self.2 (hX ω)
  have h2 : X⁻ = 0 := funext fun ω => by rw [Pi.negPart_apply]; exact negPart_eq_zero.2 (hX ω)
  have h0 : P.lexpectation 0 = 0 := by simp [lexpectation]
  unfold generalExpectation
  rw [h1, h2, h0, if_neg (fun h => ENNReal.zero_ne_top h.2), EReal.coe_ennreal_zero, sub_zero]

/-- Agreement for `nt-def-expectation-of-a-general-possibly-infinite-possibly-non-exis`: a
constant random variable `c`, of either sign, has expectation `c`.
Catalogue: nt-def-expectation-of-a-general-possibly-infinite-possibly-non-exis. -/
theorem generalExpectation_const {Ω : Type*} (P : PMF Ω) (c : ℝ) :
    P.generalExpectation (fun _ => c) = some (c : EReal) := by
  have h1 : (fun _ : Ω => c)⁺ = fun _ => c⁺ := funext fun _ => Pi.posPart_apply _ _
  have h2 : (fun _ : Ω => c)⁻ = fun _ => c⁻ := funext fun _ => Pi.negPart_apply _ _
  unfold generalExpectation
  rw [h1, h2, (lexpectation_const P _).1, (lexpectation_const P _).1,
    if_neg (fun h => ENNReal.ofReal_ne_top h.1), EReal.coe_ennreal_ofReal,
    EReal.coe_ennreal_ofReal, max_eq_left (posPart_nonneg c), max_eq_left (negPart_nonneg c),
    ← EReal.coe_sub, posPart_sub_negPart]

/-- Characterisation instance for
`nt-def-expectation-of-a-general-possibly-infinite-possibly-non-exis`: under `P(k) = 2^{-k}`,
`X(k) = 2^k` has `E[X⁺] = ∞` and `E[X⁻] = 0`, so `E[X] = +∞` exists.
Catalogue: nt-def-expectation-of-a-general-possibly-infinite-possibly-non-exis. -/
theorem generalExpectation_two_pow :
    G.generalExpectation (fun k => (2 : ℝ) ^ (k : ℕ)) = some ⊤ := by
  rw [generalExpectation_of_nonneg G (fun k => by positivity), two_pow_not_finite.2,
    EReal.coe_ennreal_top]

/-- Non-existence for `nt-def-expectation-of-a-general-possibly-infinite-possibly-non-exis`
(the analogue of `(-1)^X X²` in Example 8.47): under `P(k) = 2^{-k}`, `X(k) = (-2)^k` has
`E[X⁺] = E[X⁻] = ∞`, so `E[X]` does not exist.
Catalogue: nt-def-expectation-of-a-general-possibly-infinite-possibly-non-exis. -/
theorem generalExpectation_neg_two_pow :
    G.generalExpectation (fun k => (-2 : ℝ) ^ (k : ℕ)) = none := by
  set X : ℕ+ → ℝ := fun k => (-2 : ℝ) ^ (k : ℕ)
  have hpos : G.lexpectation X⁺ = ∞ := by
    refine lexpectation_G_eq_top (fun k => posPart_nonneg _)
      (fun n : ℕ => (⟨2 * (n + 1), by omega⟩ : ℕ+)) (fun a b h => by
        have := congrArg PNat.val h; simp at this; omega) fun n => ?_
    show 1 ≤ ((-2 : ℝ) ^ (2 * (n + 1)))⁺ * (1 / 2 : ℝ) ^ (2 * (n + 1))
    rw [pow_mul, show (-2 : ℝ) ^ 2 = 4 by norm_num, posPart_eq_self.2 (by positivity), pow_mul,
      ← mul_pow]
    norm_num
  have hneg : G.lexpectation X⁻ = ∞ := by
    refine lexpectation_G_eq_top (fun k => negPart_nonneg _)
      (fun n : ℕ => (⟨2 * n + 1, by omega⟩ : ℕ+)) (fun a b h => by
        have := congrArg PNat.val h; simp at this; omega) fun n => ?_
    show 1 ≤ ((-2 : ℝ) ^ (2 * n + 1))⁻ * (1 / 2 : ℝ) ^ (2 * n + 1)
    rw [Odd.neg_pow ⟨n, rfl⟩, negPart_eq_neg.2 (neg_nonpos.2 (by positivity)), neg_neg,
      ← mul_pow]
    norm_num
  unfold generalExpectation
  rw [if_pos ⟨hpos, hneg⟩]

/-- Test of `nt-def-expectation-of-a-general-possibly-infinite-possibly-non-exis`
(Example 8.47, on a geometric distribution): `X(k) = (3/2)^k` under `P(k) = 2^{-k}` has finite
expectation `E[X] = 3`, while `E[X²] = ∞`.
Catalogue: nt-def-expectation-of-a-general-possibly-infinite-possibly-non-exis. -/
theorem generalExpectation_three_halves :
    G.generalExpectation (fun k => ((3 : ℝ) / 2) ^ (k : ℕ)) = some ((3 : ℝ) : EReal) ∧
      G.generalExpectation (fun k => (((3 : ℝ) / 2) ^ (k : ℕ)) ^ 2) = some ⊤ := by
  refine ⟨?_, ?_⟩
  · rw [generalExpectation_of_nonneg G (fun k => by positivity), three_halves_finite.2.2.1,
      EReal.coe_ennreal_ofReal, max_eq_left (by norm_num)]
  · rw [generalExpectation_of_nonneg G (fun k => by positivity), three_halves_finite.2.2.2,
      EReal.coe_ennreal_top]

lemma lexpectation_eq_top_of_harmonic {Ω : Type*} (P : PMF Ω) {Y : Ω → ℝ}
    (hY : ∀ ω, 0 ≤ Y ω) (e : ℕ → Ω) (he : Function.Injective e) {a : ℝ} (ha : 0 < a)
    (h : ∀ n : ℕ, a / ((n : ℝ) + 1) ≤ Y (e n) * (P (e n)).toReal) :
    P.lexpectation Y = ∞ := by
  by_contra hne
  have h1 : ∑' n, ENNReal.ofReal (Y (e n)) * P (e n) ≠ ∞ :=
    ne_top_of_le_ne_top hne (ENNReal.tsum_comp_le_tsum_of_injective he _)
  have h2 : Summable fun n => Y (e n) * (P (e n)).toReal :=
    (ENNReal.summable_toReal h1).congr fun n => by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hY _)]
  have h3 : Summable fun n : ℕ => a / ((n : ℝ) + 1) :=
    h2.of_nonneg_of_le (fun n => by positivity) h
  have h4 : Summable fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹ :=
    (h3.mul_left a⁻¹).congr fun n => by push_cast; field_simp
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).1 h4)

lemma summable_inv_sq : Summable fun k : ℕ+ => (((k : ℕ) : ℝ) ^ 2)⁻¹ :=
  summable_pnat_iff_summable_succ (f := fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) |>.2
    ((summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 (by norm_num)))

lemma summable_inv_cube : Summable fun k : ℕ+ => (((k : ℕ) : ℝ) ^ 3)⁻¹ :=
  summable_pnat_iff_summable_succ (f := fun n : ℕ => ((n : ℝ) ^ 3)⁻¹) |>.2
    ((summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 (by norm_num)))

/-- The normalising constant `c = Σ_{k ≥ 1} 1/k³` of Example 8.45. -/
def invCubeConst : ℝ := ∑' k : ℕ+, (((k : ℕ) : ℝ) ^ 3)⁻¹

lemma invCubeConst_pos : 0 < invCubeConst :=
  summable_inv_cube.tsum_pos (fun k => by positivity) 1 (by norm_num)

lemma tsum_ofReal_inv_cube :
    ∑' k : ℕ+, ENNReal.ofReal (((k : ℕ) : ℝ) ^ 3)⁻¹ = ENNReal.ofReal invCubeConst :=
  (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) summable_inv_cube).symm

/-- The distribution of Example 8.45 on the positive integers, `P(k) = 1/(c k³)` with
`c = Σ_{k ≥ 1} 1/k³`. -/
@[irreducible] def invCube : PMF ℕ+ :=
  PMF.normalize (fun k => ENNReal.ofReal (((k : ℕ) : ℝ) ^ 3)⁻¹)
    (by rw [tsum_ofReal_inv_cube]; exact (ENNReal.ofReal_pos.2 invCubeConst_pos).ne')
    (by rw [tsum_ofReal_inv_cube]; exact ENNReal.ofReal_ne_top)

lemma invCube_toReal (k : ℕ+) :
    (invCube k).toReal = 1 / (invCubeConst * ((k : ℕ) : ℝ) ^ 3) := by
  unfold invCube
  rw [PMF.normalize_apply, tsum_ofReal_inv_cube, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal invCubeConst_pos.le, one_div,
    mul_inv, mul_comm]

/-- Example for `nt-def-expectation-of-a-general-possibly-infinite-possibly-non-exis`
(Example 8.47, on the distribution of Example 8.45): under `P(k) = 1/(c k³)` on the positive
integers, `c = Σ_{k ≥ 1} 1/k³`, the random variable `X(k) = k` has finite expectation
(`Σ 1/k²` converges), `E[X²] = +∞` (`Σ 1/k` diverges), and `(-1)^X X²` has no expectation
(`generalExpectation` returns `none`).
Catalogue: nt-def-expectation-of-a-general-possibly-infinite-possibly-non-exis. -/
theorem generalExpectation_inv_cube :
    invCube.HasFiniteExpectation (fun k => ((k : ℕ) : ℝ)) ∧
      invCube.generalExpectation (fun k => ((k : ℕ) : ℝ) ^ 2) = some ⊤ ∧
      invCube.generalExpectation (fun k => (-1) ^ (k : ℕ) * ((k : ℕ) : ℝ) ^ 2) = none := by
  have hc := invCubeConst_pos
  refine ⟨?_, ?_, ?_⟩
  · refine absolutelySummable_iff_summable_abs.2 ?_
    refine (summable_inv_sq.mul_left invCubeConst⁻¹).congr fun k => ?_
    have hk : (0 : ℝ) < (k : ℕ) := by exact_mod_cast k.pos
    rw [invCube_toReal, abs_of_nonneg (by positivity)]
    field_simp
  · rw [generalExpectation_of_nonneg invCube (fun k => by positivity),
      lexpectation_eq_top_of_harmonic invCube (fun k => by positivity) Nat.succPNat
        Nat.succPNat_injective (inv_pos.2 hc) fun n => ?_, EReal.coe_ennreal_top]
    rw [invCube_toReal, Nat.succPNat_coe]
    push_cast
    have : (0 : ℝ) < n + 1 := by positivity
    field_simp
    exact le_rfl
  · have hpos : invCube.lexpectation
        (fun k : ℕ+ => (-1) ^ (k : ℕ) * ((k : ℕ) : ℝ) ^ 2)⁺ = ∞ := by
      refine lexpectation_eq_top_of_harmonic invCube (fun k => posPart_nonneg _)
        (fun n => Nat.succPNat (2 * n + 1))
        (Nat.succPNat_injective.comp fun a b h => by omega) (a := invCubeConst⁻¹ / 2)
        (by positivity) fun n => ?_
      rw [Pi.posPart_apply, invCube_toReal, Nat.succPNat_coe, Nat.succ_eq_add_one,
        show 2 * n + 1 + 1 = 2 * (n + 1) by ring, pow_mul, neg_one_sq, one_pow, one_mul,
        posPart_eq_self.2 (by positivity)]
      push_cast
      have : (0 : ℝ) < n + 1 := by positivity
      apply le_of_eq
      field_simp
    have hneg : invCube.lexpectation
        (fun k : ℕ+ => (-1) ^ (k : ℕ) * ((k : ℕ) : ℝ) ^ 2)⁻ = ∞ := by
      refine lexpectation_eq_top_of_harmonic invCube (fun k => negPart_nonneg _)
        (fun n => Nat.succPNat (2 * n))
        (Nat.succPNat_injective.comp fun a b h => by omega) (a := invCubeConst⁻¹ / 2)
        (by positivity) fun n => ?_
      rw [Pi.negPart_apply, invCube_toReal, Nat.succPNat_coe, Nat.succ_eq_add_one,
        Odd.neg_one_pow ⟨n, rfl⟩, neg_one_mul, negPart_eq_neg.2 (neg_nonpos.2 (by positivity)),
        neg_neg]
      push_cast
      have h1 : (0 : ℝ) < 2 * n + 1 := by positivity
      have h2 : ((2 : ℝ) * n + 1) ^ 2 * (1 / (invCubeConst * (2 * n + 1) ^ 3)) =
          invCubeConst⁻¹ / (2 * n + 1) := by
        field_simp
      rw [h2, div_div]
      gcongr
      linarith
    unfold generalExpectation
    rw [if_pos ⟨hpos, hneg⟩]

/-- Agreement of `nt-def-variance-2` with the finite variance of §8.4: on a finite sample space the
variance exists and is `Var[X]` of `Canon.Probability.Finite.Expectation`.
Catalogue: nt-def-variance-2. -/
theorem generalVariance_fintype {Ω : Type*} [Fintype Ω] (P : PMF Ω) (X : Ω → ℝ) :
    P.generalVariance X = some (ENNReal.ofReal (P.variance X)) := by
  obtain ⟨hfin, hμ⟩ := seriesExpectation_fintype P X
  unfold generalVariance
  rw [if_pos hfin, hμ, variance, lexpectation, tsum_fintype (L := .unconditional _)]
  show some (∑ ω, ENNReal.ofReal ((X ω - P.expectation X) ^ 2) * P ω) =
    some (ENNReal.ofReal (∑ ω, (X ω - P.expectation X) ^ 2 * (P ω).toReal))
  rw [ENNReal.ofReal_sum_of_nonneg (fun ω _ => by positivity)]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (P.apply_ne_top ω)]

/-- Degenerate case of `nt-def-variance-2`: a constant random variable on any countable sample
space has variance `0`.
Catalogue: nt-def-variance-2. -/
theorem generalVariance_const {Ω : Type*} (P : PMF Ω) (c : ℝ) :
    P.generalVariance (fun _ => c) = some 0 := by
  have hs : Summable fun ω => (P ω).toReal :=
    ENNReal.summable_toReal (by rw [P.tsum_coe]; exact ENNReal.one_ne_top)
  have hfin : P.HasFiniteExpectation fun _ => c :=
    absolutelySummable_iff_summable_abs.2 ((hs.mul_left |c|).congr fun ω => by
      rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg])
  have hμ : P.seriesExpectation (fun _ => c) = c := by
    rw [seriesExpectation, tsum_mul_left, ← ENNReal.tsum_toReal_eq (fun ω => P.apply_ne_top ω),
      P.tsum_coe, ENNReal.toReal_one, mul_one]
  unfold generalVariance
  rw [if_pos hfin, hμ]
  simp [lexpectation]

/-- Non-existence for `nt-def-variance-2`: under `P(k) = 2^{-k}`, `X(k) = 2^k` does not have
finite expectation (`E[X] = ∞`), so its variance does not exist.
Catalogue: nt-def-variance-2. -/
theorem generalVariance_two_pow :
    G.generalVariance (fun k => (2 : ℝ) ^ (k : ℕ)) = none := by
  unfold generalVariance
  rw [if_neg two_pow_not_finite.1]

end ProbabilityDiscreteBasicSanity
