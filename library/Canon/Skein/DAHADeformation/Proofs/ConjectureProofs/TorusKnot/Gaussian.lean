/-
The values in the sphere of the skeins of the Clifford torus around a torus knot of type (4, 3).
-/
import Canon.Lemmas.Skein.LaurentModel
import Canon.Skein.DAHADeformation.Proofs.ConjectureProofs.TorusKnot.Expansion
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Gaussian sums of the torus knot

In the sphere the element `x * S_{n-1}((3, -4)_T) * y` of the skein algebra of the Clifford torus,
with `x` and `y` powers of `(1, -1)_T`, has as value a combination of the sums
`∑ (-1) ^ j A ^ (12 j ^ 2 + b j)` over `|j| < n`, `j ≡ n - 1`. For `‖A‖ < 1` each of them tends to a
limit of each parity super-exponentially, and for `A = 1 / 10` the two limits of the knot itself
differ in absolute value.

## Main definitions

* `ConjectureProofs.DAHA.sphereValue`, `ConjectureProofs.DAHA.torusKnotValue`.

## Main results

* `ConjectureProofs.DAHA.exists_hasExpansion_torusKnotValue`,
  `ConjectureProofs.DAHA.norm_ne_norm_of_hasExpansion`.
-/

open Filter Topology Skein Skein.QuantumTorus Skein.LaurentModel Polynomial

noncomputable section

namespace ConjectureProofs.DAHA

/-- A sequence whose second differences in steps of two are negligible has limits of each parity,
up to a negligible error; the limits are the sums of the tails. -/
theorem exists_isNegligible_sub {f : ℕ → ℂ} (hd : IsNegligible fun n => f (n + 2) - f n) :
    ∃ L : ZMod 2 → ℂ, IsNegligible (fun n => f n - L n) ∧
      ∀ n : ℕ, L n = f n + ∑' j, (f (n + 2 * j + 2) - f (n + 2 * j)) := by
  set d : ℕ → ℂ := fun n => f (n + 2) - f n with hd'
  have key : ∀ B : ℝ, 1 ≤ B → ∀ᶠ n in atTop, ‖d n‖ ≤ (B ^ n)⁻¹ := fun B hB => by
    refine ((hd (B : ℂ)).norm.eventually (ge_mem_nhds (show ‖(0 : ℂ)‖ < 1 by simp))).mono
      fun n hn => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (zero_lt_one.trans_le hB)] at hn
    rwa [← one_div, le_div_iff₀ (by positivity)]
  have hsum : Summable d := Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num))
    (by simpa [inv_pow] using key 2 one_le_two)
  have hsub : ∀ n, Summable fun j => d (n + 2 * j) := fun n =>
    hsum.comp_injective fun i j h => by simpa using h
  set T : ℕ → ℂ := fun n => ∑' j, d (n + 2 * j) with hT
  have hstep : ∀ n, T n = d n + T (n + 2) := fun n => by
    simp only [hT]
    rw [(hsub n).tsum_eq_zero_add, mul_zero, add_zero]
    exact congrArg _ (tsum_congr fun j => congrArg d (by ring))
  have hper : ∀ n : ℕ, f n + T n = f (n % 2) + T (n % 2) := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => rfl
    | one => rfl
    | more n ih _ => rw [Nat.add_mod_right, ← ih, hstep n]; simp only [hd']; ring
  have hval : ∀ n : ℕ, (n : ZMod 2).val = n % 2 := fun n => ZMod.val_natCast 2 n
  refine ⟨fun π => f π.val + T π.val, ?_, fun n => by dsimp only; rw [hval, ← hper]⟩
  suffices hneg : IsNegligible T by
    refine hneg.neg.congr (Eventually.of_forall fun n => ?_)
    dsimp only [Pi.neg_apply]
    rw [hval, ← hper]
    ring
  intro b
  set B : ℝ := 2 * (‖b‖ + 1) with hBdef
  have hB : 2 ≤ B := by rw [hBdef]; linarith [norm_nonneg b]
  obtain ⟨N, hN⟩ := eventually_atTop.1 (key B (one_le_two.trans hB))
  refine squeeze_zero_norm' ((eventually_ge_atTop N).mono fun n hn => ?_)
    (show Tendsto (fun n : ℕ => 2 * (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num)).const_mul 2)
  have hle : ∀ j, ‖d (n + 2 * j)‖ ≤ (B ^ n)⁻¹ * 2⁻¹ ^ j := fun j => by
    refine (hN _ (by omega)).trans ?_
    rw [pow_add, mul_inv, inv_pow, pow_mul]
    gcongr
    nlinarith
  have hg := (hasSum_geometric_two.mul_left (B ^ n)⁻¹)
  simp only [one_div] at hg
  have hTn : ‖T n‖ ≤ (B ^ n)⁻¹ * 2 := tsum_of_norm_bounded hg hle
  rw [norm_mul, norm_pow]
  calc ‖T n‖ * ‖b‖ ^ n ≤ (B ^ n)⁻¹ * 2 * ‖b‖ ^ n := by gcongr
    _ ≤ 2 * 2⁻¹ ^ n := by
      rw [mul_comm _ (2 : ℝ), mul_assoc, ← inv_pow, ← mul_pow]
      gcongr
      rw [inv_mul_le_iff₀ (by positivity), hBdef]
      linarith

variable (A : ℂˣ)

/-- The sum of `(-1) ^ j A ^ (12 j ^ 2 + b j)` over `|j| < n` of the parity of `n - 1`. -/
def gaussianSum (b : ℤ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range n, (((-1) ^ ((n : ℤ) - 1 - 2 * k) *
    A ^ (12 * ((n : ℤ) - 1 - 2 * k) ^ 2 + b * ((n : ℤ) - 1 - 2 * k)) : ℂˣ) : ℂ)

/-- Two more colours add the two outermost terms. -/
theorem gaussianSum_add_two (b : ℤ) (n : ℕ) :
    gaussianSum A b (n + 2) - gaussianSum A b n =
      (((-1) ^ ((n : ℤ) + 1) * A ^ (12 * ((n : ℤ) + 1) ^ 2 + b * ((n : ℤ) + 1)) : ℂˣ) : ℂ) +
        (((-1) ^ ((n : ℤ) + 1) * A ^ (12 * ((n : ℤ) + 1) ^ 2 - b * ((n : ℤ) + 1)) : ℂˣ) : ℂ) := by
  rw [gaussianSum, Finset.sum_range_succ', Finset.sum_range_succ, gaussianSum]
  have e : ∀ k : ℕ, ((n + 2 : ℕ) : ℤ) - 1 - 2 * ((k + 1 : ℕ) : ℤ) = (n : ℤ) - 1 - 2 * k :=
    fun k => by push_cast; ring
  simp only [e]
  rw [show (n : ℤ) - 1 - 2 * (n : ℤ) = -((n : ℤ) + 1) by ring,
    show ((n + 2 : ℕ) : ℤ) - 1 - 2 * ((0 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring,
    neg_one_zpow_neg, neg_sq, show b * -((n : ℤ) + 1) = -(b * ((n : ℤ) + 1)) by ring,
    ← sub_eq_add_neg]
  ring

/-- The increments of a Gaussian sum are negligible. -/
theorem isNegligible_gaussianSum_sub (hA : ‖(A : ℂ)‖ < 1) (b : ℤ) :
    IsNegligible fun n => gaussianSum A b (n + 2) - gaussianSum A b n := by
  intro x
  have h1 : ∀ c : ℤ, Tendsto (fun n : ℕ =>
      ‖(((-1) ^ ((n : ℤ) + 1) * A ^ (12 * ((n : ℤ) + 1) ^ 2 + c * ((n : ℤ) + 1)) : ℂˣ) : ℂ)‖ *
        ‖x‖ ^ n) atTop (𝓝 0) := fun c => by
    have ha : (0 : ℝ) < ‖(A : ℂ)‖ := by simp
    set a := ‖(A : ℂ)‖
    set y : ℝ := a ^ c * (‖x‖ + 1) with hy
    have hy0 : 0 < y := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.1 <|
      (tendsto_pow_atTop_nhds_zero_of_lt_one ha.le hA).eventually
        (ge_mem_nhds (show 0 < 1 / (2 * y) by positivity))
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity)
      ((eventually_ge_atTop N).mono fun n hn => ?_)
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)).comp
        (tendsto_add_atTop_nat 1))
    have e : ‖(((-1) ^ ((n : ℤ) + 1) * A ^ (12 * ((n : ℤ) + 1) ^ 2 + c * ((n : ℤ) + 1)) : ℂˣ) :
        ℂ)‖ = (a ^ (12 * (n + 1)) * a ^ c) ^ (n + 1) := by
      rw [Units.val_mul, norm_mul, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val,
        norm_zpow, norm_zpow, Units.val_neg, Units.val_one, norm_neg, norm_one, one_zpow, one_mul,
        mul_pow, ← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
        ← zpow_add₀ ha.ne']
      congr 1
      push_cast
      ring
    rw [e, Function.comp_apply]
    calc (a ^ (12 * (n + 1)) * a ^ c) ^ (n + 1) * ‖x‖ ^ n
        ≤ (a ^ (12 * (n + 1)) * a ^ c) ^ (n + 1) * (‖x‖ + 1) ^ (n + 1) := by
          gcongr ?_ * ?_
          exact (pow_le_pow_left₀ (norm_nonneg x) (by linarith) n).trans
            (pow_le_pow_right₀ (by linarith [norm_nonneg x]) n.le_succ)
      _ = (a ^ (12 * (n + 1)) * y) ^ (n + 1) := by rw [← mul_pow, hy, mul_assoc]
      _ ≤ 2⁻¹ ^ (n + 1) := by
          gcongr
          have h := hN (12 * (n + 1)) (by omega)
          rw [le_div_iff₀ (by positivity)] at h
          linarith
  refine squeeze_zero_norm (fun n => ?_) (by simpa only [add_zero] using (h1 b).add (h1 (-b)))
  dsimp only
  rw [gaussianSum_add_two, norm_mul, norm_pow, neg_mul, ← sub_eq_add_neg, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)

/-- The linear functional of the Laurent model which is the value in the sphere of the core of
the solid torus with zero framing. -/
def sphereValue : (ℤ →₀ ℂ) →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ fun n =>
    (((-1) ^ (n - 1) * A ^ (2 * n) : ℂˣ) : ℂ) / ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)

/-- The value in the sphere of `x * S_{n-1}((3, -4)_T) * y`. -/
def torusKnotValue (x y : QuantumTorus ℂ A detForm) (n : ℕ) : ℂ :=
  sphereValue A (rep A
    (x * (aeval (threaded A detForm (3, -4)) (Chebyshev.S ℂ ((n : ℤ) - 1)) :
      symmetricSubalgebra A detForm) * y) (anti 1))

/-- `S_m` of a threaded element is the sum of the powers of its generator. -/
theorem coe_aeval_threaded_chebyshevS (v : ℤ × ℤ) (m : ℕ) :
    ((aeval (threaded A detForm v) (Chebyshev.S ℂ (m : ℤ)) : symmetricSubalgebra A detForm) :
        QuantumTorus ℂ A detForm) =
      ∑ k ∈ Finset.range (m + 1), e A detForm (((m : ℤ) - 2 * k) • v) := by
  have hmul : ∀ a b : ℤ, e A detForm (a • v) * e A detForm (b • v) =
      e A detForm ((a + b) • v) := fun a b => by
    rw [e_mul_e, add_smul,
      show detForm (a • v) (b • v) = 0 by simp [detForm]; ring, zpow_zero, Units.val_one, one_smul]
  have hK : ((threaded A detForm v : symmetricSubalgebra A detForm) : QuantumTorus ℂ A detForm) =
      e A detForm ((1 : ℤ) • v) + e A detForm ((-1 : ℤ) • v) := by
    rw [coe_threaded, one_smul, neg_one_smul]
  induction m using Nat.twoStepInduction with
  | zero => simp [e_zero]
  | one =>
    rw [Nat.cast_one, Chebyshev.S_one, aeval_X, hK, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  | more m ih0 ih1 =>
    rw [show ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 by push_cast; ring, Chebyshev.S_add_two, map_sub,
      map_mul, aeval_X, Subalgebra.coe_sub, Subalgebra.coe_mul,
      show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, ih1, ih0, hK, add_mul,
      Finset.mul_sum, Finset.mul_sum]
    simp only [hmul]
    have e1 : ∀ k : ℕ, (1 : ℤ) + (((m + 1 : ℕ) : ℤ) - 2 * k) = (m : ℤ) + 2 - 2 * k :=
      fun k => by push_cast; ring
    have e2 : ∀ k : ℕ, (-1 : ℤ) + (((m + 1 : ℕ) : ℤ) - 2 * k) = (m : ℤ) - 2 * k :=
      fun k => by push_cast; ring
    simp only [e1, e2]
    rw [Finset.sum_range_succ (fun k : ℕ => e A detForm (((m : ℤ) - 2 * k) • v)) (m + 1),
      Finset.sum_range_succ (fun k : ℕ => e A detForm (((m : ℤ) + 2 - 2 * k) • v)) (m + 2),
      show (m : ℤ) + 2 - 2 * ((m + 2 : ℕ) : ℤ) = (m : ℤ) - 2 * ((m + 1 : ℕ) : ℤ) by push_cast; ring]
    abel

/-- The value of a monomial between the two powers of the twisted core. -/
theorem sphereValue_rep_e_anti_one (p q : ℤ) :
    sphereValue A (rep A (e A detForm (p, q)) (anti 1)) =
      (((-1) ^ (p + q) * A ^ (-(p * q) + 2 * p) : ℂˣ) : ℂ) *
        (((A ^ (2 - 2 * q) : ℂˣ) : ℂ) - ((A ^ (2 * q - 2) : ℂˣ) : ℂ)) /
          ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) := by
  have hm : ∀ a b c d : ℤ, (-1 : ℂˣ) ^ a * A ^ b * ((-1) ^ c * A ^ d) =
      (-1) ^ (a + c) * A ^ (b + d) := fun a b c d => by
    rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add]
  rw [rep_e, anti, map_sub, map_sub, op_single, op_single, sphereValue,
    Finsupp.linearCombination_single, Finsupp.linearCombination_single, smul_eq_mul, smul_eq_mul,
    mul_one, mul_one, weight, weight, mul_sub, sub_div, mul_div_assoc', mul_div_assoc',
    ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul]
  dsimp only
  rw [hm, hm, mul_assoc ((-1 : ℂˣ) ^ (p + q)), mul_assoc ((-1 : ℂˣ) ^ (p + q)), ← zpow_add,
    ← zpow_add]
  have h2 : (-1 : ℂˣ) ^ (p + q - 2) = (-1) ^ (p + q) := by simp [zpow_sub]
  rw [show q + (-1 + p - 1) = p + q - 2 by ring, h2]
  ring_nf

/-- The value between the monomials of exponents `a` and `b` in the twisted core, by Gaussian
sums. -/
theorem torusKnotValue_e (a b : ℤ) (n : ℕ) :
    torusKnotValue A (e A detForm (a, -a)) (e A detForm (b, -b)) n =
      ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)⁻¹ *
        (((A ^ ((a + b) ^ 2 + 4 * (a + b) + 2) : ℂˣ) : ℂ) *
            gaussianSum A (b - a + 7 * (a + b) + 14) n -
          ((A ^ ((a + b) ^ 2 - 2) : ℂˣ) : ℂ) * gaussianSum A (b - a + 7 * (a + b) - 2) n) := by
  have hd : ∀ u v : ℤ × ℤ, detForm u v = u.1 * v.2 - u.2 * v.1 := fun _ _ => rfl
  rcases n with _ | n
  · simp [torusKnotValue, gaussianSum]
  rw [torusKnotValue, show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring,
    coe_aeval_threaded_chebyshevS, Finset.mul_sum, Finset.sum_mul, map_sum, LinearMap.sum_apply,
    map_sum, gaussianSum, gaussianSum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show ((n + 1 : ℕ) : ℤ) - 1 - 2 * k = (n : ℤ) - 2 * k by push_cast; ring]
  generalize (n : ℤ) - 2 * k = j
  rw [e_mul_e, smul_mul_assoc, e_mul_e, smul_smul, map_smul, LinearMap.smul_apply, map_smul,
    smul_eq_mul]
  simp only [hd, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, sphereValue_rep_e_anti_one]
  rw [show a + j * 3 + b + (-a + j * -4 + -b) = -j by ring, neg_one_zpow_neg]
  simp only [mul_sub, div_eq_inv_mul, mul_comm _⁻¹, ← mul_assoc, ← Units.val_mul,
    mul_comm ((-1 : ℂˣ) ^ j), ← zpow_add]
  ring_nf
  simp only [mul_right_comm _ ((-1 : ℂˣ) ^ j), ← zpow_add]
  ring_nf

/-- The value between powers of the twisted core has an expansion with constant values. -/
theorem exists_hasExpansion_torusKnotValue (hA : ‖(A : ℂ)‖ < 1) (i l : ℕ) :
    ∃ H : ZMod 2 → ℂ, HasExpansion A
      (torusKnotValue A ((threaded A detForm (1, -1) : symmetricSubalgebra A detForm) ^ i)
        ((threaded A detForm (1, -1) : symmetricSubalgebra A detForm) ^ l))
      fun π _ => H π := by
  set S : Submodule ℂ (QuantumTorus ℂ A detForm) :=
    Submodule.span ℂ (Set.range fun a : ℤ => e A detForm (a, -a))
  have hpow : ∀ i : ℕ, ((threaded A detForm (1, -1) : symmetricSubalgebra A detForm) :
      QuantumTorus ℂ A detForm) ^ i ∈ S := fun i => by
    induction i with
    | zero => exact Submodule.subset_span ⟨0, by rw [pow_zero]; exact e_zero⟩
    | succ i ih =>
      rw [pow_succ', coe_threaded]
      rw [coe_threaded] at ih
      generalize (e A detForm (1, -1) + e A detForm (-(1, -1))) ^ i = z at ih ⊢
      induction ih using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, rfl⟩ := hx
        rw [add_mul, e_mul_e, e_mul_e]
        exact add_mem
          (S.smul_mem _ (Submodule.subset_span ⟨1 + a, by simp [Prod.mk_add_mk]; ring_nf⟩))
          (S.smul_mem _ (Submodule.subset_span ⟨-1 + a, by simp [Prod.mk_add_mk]; ring_nf⟩))
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
      | smul r x _ hx => rw [mul_smul_comm]; exact S.smul_mem r hx
  suffices h : ∀ x ∈ S, ∀ y ∈ S,
      ∃ H : ZMod 2 → ℂ, HasExpansion A (torusKnotValue A x y) fun π _ => H π by
    simpa using h _ (hpow i) _ (hpow l)
  intro x hx y hy
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    obtain ⟨L, hL, -⟩ := exists_isNegligible_sub
      (isNegligible_gaussianSum_sub A hA (b - a + 7 * (a + b) + 14))
    obtain ⟨M, hM, -⟩ := exists_isNegligible_sub
      (isNegligible_gaussianSum_sub A hA (b - a + 7 * (a + b) - 2))
    set d := ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)⁻¹
    set c₁ := ((A ^ ((a + b) ^ 2 + 4 * (a + b) + 2) : ℂˣ) : ℂ)
    set c₂ := ((A ^ ((a + b) ^ 2 - 2) : ℂˣ) : ℂ)
    refine ⟨fun π => d * (c₁ * L π - c₂ * M π), fun π => IsLaurentFunction.const _,
      ((hL.mul_pow (d * c₁) 1).sub (hM.mul_pow (d * c₂) 1)).congr
        (Eventually.of_forall fun n => ?_)⟩
    rw [torusKnotValue_e, Pi.sub_apply]
    ring
  | zero_left y hy =>
    have h0 : torusKnotValue A 0 y = 0 := by funext n; simp [torusKnotValue]
    exact ⟨0, h0 ▸ HasExpansion.zero⟩
  | zero_right x hx =>
    have h0 : torusKnotValue A x 0 = 0 := by funext n; simp [torusKnotValue]
    exact ⟨0, h0 ▸ HasExpansion.zero⟩
  | add_left x x' y _ _ _ ih ih' =>
    obtain ⟨H, hH⟩ := ih
    obtain ⟨H', hH'⟩ := ih'
    refine ⟨H + H', ?_⟩
    convert hH.add hH' using 1 <;> funext n <;> simp [torusKnotValue, add_mul]
  | add_right x y y' _ _ _ ih ih' =>
    obtain ⟨H, hH⟩ := ih
    obtain ⟨H', hH'⟩ := ih'
    refine ⟨H + H', ?_⟩
    convert hH.add hH' using 1 <;> funext n <;> simp [torusKnotValue, mul_add]
  | smul_left r x y _ _ ih =>
    obtain ⟨H, hH⟩ := ih
    refine ⟨r • H, ?_⟩
    convert hH.const_mul r using 1 <;> funext n <;> simp [torusKnotValue]
  | smul_right r x y _ _ ih =>
    obtain ⟨H, hH⟩ := ih
    refine ⟨r • H, ?_⟩
    convert hH.const_mul r using 1 <;> funext n <;> simp [torusKnotValue]

/-- The two limits of the value of the knot itself at `A = 1 / 10` differ in absolute value. -/
theorem norm_ne_norm_of_hasExpansion (hA : (A : ℂ) = 1 / 10) {H : ZMod 2 → ℂˣ → ℂ}
    (hH : HasExpansion A (torusKnotValue A 1 1) H) : ‖H 1 A‖ ≠ ‖H 0 A⁻¹‖ := by
  have hA1 : ‖(A : ℂ)‖ < 1 := by norm_num [hA]
  have hnA : ∀ k : ℤ, ‖((A ^ k : ℂˣ) : ℂ)‖ = (10 : ℝ) ^ (-k) := fun k => by
    rw [Units.val_zpow_eq_zpow_val, norm_zpow, hA, zpow_neg, ← inv_zpow]
    norm_num
  obtain ⟨L, hL, hLv⟩ := exists_isNegligible_sub (isNegligible_gaussianSum_sub A hA1 14)
  obtain ⟨M, hM, hMv⟩ := exists_isNegligible_sub (isNegligible_gaussianSum_sub A hA1 (-2))
  set d := ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)⁻¹
  set c₁ : ℂ := ((A ^ (2 : ℤ) : ℂˣ) : ℂ)
  set c₂ : ℂ := ((A ^ (-2 : ℤ) : ℂˣ) : ℂ)
  have hval : HasExpansion A (torusKnotValue A 1 1) fun π _ => d * (c₁ * L π - c₂ * M π) := by
    refine ⟨fun π => IsLaurentFunction.const _, ((hL.mul_pow (d * c₁) 1).sub
      (hM.mul_pow (d * c₂) 1)).congr (Eventually.of_forall fun n => ?_)⟩
    have h := torusKnotValue_e A 0 0 n
    rw [neg_zero, show e A detForm ((0 : ℤ), (0 : ℤ)) = (1 : QuantumTorus ℂ A detForm) from e_zero]
      at h
    rw [h, Pi.sub_apply, show ((0 : ℤ) + 0) ^ 2 + 4 * (0 + 0) + 2 = 2 by norm_num,
      show ((0 : ℤ) + 0) ^ 2 - 2 = -2 by norm_num,
      show (0 : ℤ) - 0 + 7 * (0 + 0) + 14 = 14 by norm_num,
      show (0 : ℤ) - 0 + 7 * (0 + 0) - 2 = -2 by norm_num]
    ring
  rw [hH.unique hA1 hval 1 A, hH.unique hA1 hval 0 A⁻¹, norm_mul, norm_mul]
  have hd0 : d ≠ 0 := by
    norm_num [d, Units.val_inv_eq_inv_val, hA]
  rw [Ne, mul_right_inj' (norm_ne_zero_iff.2 hd0)]
  -- the increments of the two sums
  have hterm : ∀ (k : ℤ) (n : ℕ), ‖(((-1) ^ ((n : ℤ) + 1) * A ^ k : ℂˣ) : ℂ)‖ = 10 ^ (-k) :=
    fun k n => by rw [Units.val_mul, norm_mul, hnA, Units.val_zpow_eq_zpow_val, norm_zpow]; simp
  have htail : ∀ b : ℤ, |b| ≤ 14 → ∀ n : ℕ, 1 ≤ n →
      ‖∑' j, (gaussianSum A b (n + 2 * j + 2) - gaussianSum A b (n + 2 * j))‖ ≤ 1 / 1000 := by
    intro b hb n hn
    refine (tsum_of_norm_bounded (hasSum_geometric_two.mul_left (2 / 10 ^ 5 : ℝ))
      fun j => ?_).trans (by norm_num)
    set N : ℤ := ((n + 2 * j : ℕ) : ℤ) + 1 with hN
    have hN1 : (j : ℤ) + 2 ≤ N := by rw [hN]; push_cast; omega
    obtain ⟨hb₁, hb₂⟩ := abs_le.1 hb
    have hexp : ∀ c : ℤ, |c| ≤ 14 → (10 : ℝ) ^ (-(12 * N ^ 2 + c * N)) ≤ 10⁻¹ ^ (5 + j) := by
      intro c hc
      obtain ⟨hc₁, hc₂⟩ := abs_le.1 hc
      rw [inv_pow, ← zpow_natCast, ← zpow_neg]
      exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; nlinarith)
    have h10 : (10⁻¹ : ℝ) ^ (5 + j) ≤ 1 / 10 ^ 5 * (1 / 2) ^ j := by
      rw [pow_add, inv_pow, one_div]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) j)
        (by norm_num)
    refine (congrArg norm (gaussianSum_add_two A b _)).trans_le ((norm_add_le _ _).trans ?_)
    rw [hterm, hterm, ← hN, show 12 * N ^ 2 - b * N = 12 * N ^ 2 + -b * N by ring]
    refine (add_le_add (hexp b hb) (hexp (-b) (by rwa [abs_neg]))).trans ?_
    linarith
  have hzero : ∀ b : ℤ, |b| ≤ 14 →
      ‖∑' j, (gaussianSum A b (0 + 2 * j + 2) - gaussianSum A b (0 + 2 * j))‖ ≤
        10 ^ (-(12 + b)) + 10 ^ (-(12 - b)) + 1 / 1000 := by
    intro b hb
    obtain hsum | hsum := em (Summable fun j : ℕ =>
      gaussianSum A b (0 + 2 * j + 2) - gaussianSum A b (0 + 2 * j))
    · rw [hsum.tsum_eq_zero_add]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [mul_zero, add_zero, gaussianSum_add_two]
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [hterm, hterm]
        norm_num
      · simpa [show ∀ j, 0 + 2 * (j + 1) = 2 + 2 * j from fun j => by ring] using
          htail b hb 2 one_le_two
    · rw [tsum_eq_zero_of_not_summable hsum, norm_zero]
      positivity
  have g0 : ∀ b : ℤ, gaussianSum A b 0 = 0 := fun b => by simp [gaussianSum]
  have g1 : ∀ b : ℤ, gaussianSum A b 1 = 1 := fun b => by simp [gaussianSum]
  have hL0 := hLv 0
  have hM0 := hMv 0
  have hL1 := hLv 1
  have hM1 := hMv 1
  rw [g0, zero_add, Nat.cast_zero] at hL0 hM0
  rw [g1, Nat.cast_one] at hL1 hM1
  have eL0 := hzero 14 (by norm_num)
  have eM0 := hzero (-2) (by norm_num)
  have eL1 := htail 14 (by norm_num) 1 le_rfl
  have eM1 := htail (-2) (by norm_num) 1 le_rfl
  rw [← hL0] at eL0
  rw [← hM0] at eM0
  norm_num at eL0 eM0
  refine ne_of_gt ?_
  have hc₁ : ‖c₁‖ = 1 / 100 := by simp only [c₁]; rw [hnA]; norm_num
  have hc₂ : ‖c₂‖ = 100 := by simp only [c₂]; rw [hnA]; norm_num
  have hup : ‖c₁ * L 0 - c₂ * M 0‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, hc₁, hc₂]
    linarith
  have hlo : 50 ≤ ‖c₁ * L 1 - c₂ * M 1‖ := by
    have h1 : ‖L 1‖ ≤ 2 := by
      rw [hL1]; exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    have h2 : 999 / 1000 ≤ ‖M 1‖ := by
      rw [hM1]
      have := norm_sub_norm_le (1 : ℂ) (-(M 1 - 1))
      rw [norm_one, norm_neg, hM1, add_sub_cancel_left, sub_neg_eq_add] at this
      linarith
    have h3 := norm_sub_norm_le (c₂ * M 1) (c₁ * L 1)
    rw [norm_sub_rev, norm_mul, norm_mul, hc₁, hc₂] at h3
    linarith
  linarith

end ConjectureProofs.DAHA

end
