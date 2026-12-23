/-
Tests for the regularised limit at a collision of two points.
-/
import Canon.Published2.KZ.CollisionLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Tests for `Published2.KZ.IsCollisionLimit`

The solution `(z₁ - z₀) ^ T` on two points has the limit `1`, and a product of powers of the
differences of three points, which solves the Knizhnik–Zamolodchikov equations when the operators
are numbers, has as limit the power with the sum of two exponents. With exponent `0` a continuous
function tends to its value at the configuration with one point doubled. The limit is unique, and
need not exist.
-/

namespace Published2.KZ.CollisionLimitSanity

open Filter Topology

/-- The power `w ^ (-a)` of a positive number, for a complex number `a`. -/
private theorem exp_neg_log_smul {w : ℝ} (hw : 0 < w) (a : ℂ) :
    NormedSpace.exp (-(Real.log w : ℂ) • a) = ((w : ℂ) ^ a)⁻¹ := by
  rw [← Complex.exp_eq_exp_ℂ, smul_eq_mul, neg_mul, Complex.exp_neg,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hw.ne'), Complex.ofReal_log hw.le]

/-- On two points the difference `z₁ - z₀`, with exponent `1`, has the regularised limit `1`. -/
theorem difference : IsCollisionLimit (0 : Fin 1) (1 : ℂ) Set.univ
    (fun z : Fin 2 → ℂ => z 1 - z 0) (fun _ => 1) := by
  intro z _
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw' : (0 : ℝ) < w := hw
  change 1 = _ * (z 0 + w - z 0)
  rw [exp_neg_log_smul hw', Complex.cpow_one, add_sub_cancel_left,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hw'.ne')]

/-- The solution `(z₁ - z₀) ^ T` of the Knizhnik–Zamolodchikov equation of two points has the
regularised limit `1`, for any element `T` of a complex Banach algebra. -/
theorem power {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (T : A) :
    IsCollisionLimit (0 : Fin 1) T Set.univ
      (fun z : Fin 2 → ℂ => NormedSpace.exp (Complex.log (z 1 - z 0) • T)) (fun _ => 1) := by
  intro z _
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw' : (0 : ℝ) < w := hw
  have : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  change 1 = _ * NormedSpace.exp (Complex.log (z 0 + w - z 0) • T)
  rw [add_sub_cancel_left, ← Complex.ofReal_log hw'.le,
    ← NormedSpace.exp_add_of_commute (((Commute.refl T).smul_left _).smul_right _), ← add_smul,
    neg_add_cancel, zero_smul, NormedSpace.exp_zero]

/-- The solution `(z₁ - z₀) ^ a (z₂ - z₀) ^ b (z₂ - z₁) ^ c` of the Knizhnik–Zamolodchikov equations
of three points, for numbers as operators: when the first two points collide, the regularised limit
with exponent `a` is `(z₁ - z₀) ^ (b + c)`. -/
theorem three_points_left (a b c : ℂ) : IsCollisionLimit (0 : Fin 2) a
    {z | z 1 - z 0 ∈ Complex.slitPlane}
    (fun z : Fin 3 → ℂ => (z 1 - z 0) ^ a * (z 2 - z 0) ^ b * (z 2 - z 1) ^ c)
    (fun z => (z 1 - z 0) ^ (b + c)) := by
  intro z hz
  have hz0 : z 1 - z 0 ≠ 0 := Complex.slitPlane_ne_zero hz
  have hlim : Tendsto (fun w : ℝ => (z 1 - z 0) ^ b * (z 1 - (z 0 + w)) ^ c) (𝓝[>] 0)
      (𝓝 ((z 1 - z 0) ^ (b + c))) := by
    rw [Complex.cpow_add _ _ hz0]
    have h1 : Tendsto (fun w : ℝ => z 1 - (z 0 + (w : ℂ))) (𝓝[>] 0) (𝓝 (z 1 - z 0)) := by
      have : Continuous fun w : ℝ => z 1 - (z 0 + (w : ℂ)) := by fun_prop
      have h2 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using h2
    exact tendsto_const_nhds.mul (h1.cpow tendsto_const_nhds hz)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw' : (0 : ℝ) < w := hw
  change _ = _ * ((z 0 + w - z 0) ^ a * (z 1 - z 0) ^ b * (z 1 - (z 0 + w)) ^ c)
  rw [exp_neg_log_smul hw', add_sub_cancel_left, mul_assoc, inv_mul_cancel_left₀]
  exact fun h => hw'.ne' (Complex.ofReal_eq_zero.1 ((Complex.cpow_eq_zero_iff _ _).1 h).1)

/-- When the last two of the three points collide, the limit with exponent `c` is
`(z₁ - z₀) ^ (a + b)`. -/
theorem three_points_right (a b c : ℂ) : IsCollisionLimit (1 : Fin 2) c
    {z | z 1 - z 0 ∈ Complex.slitPlane}
    (fun z : Fin 3 → ℂ => (z 1 - z 0) ^ a * (z 2 - z 0) ^ b * (z 2 - z 1) ^ c)
    (fun z => (z 1 - z 0) ^ (a + b)) := by
  intro z hz
  have hz0 : z 1 - z 0 ≠ 0 := Complex.slitPlane_ne_zero hz
  have hlim : Tendsto (fun w : ℝ => (z 1 - z 0) ^ a * (z 1 + w - z 0) ^ b) (𝓝[>] 0)
      (𝓝 ((z 1 - z 0) ^ (a + b))) := by
    rw [Complex.cpow_add _ _ hz0]
    have h1 : Tendsto (fun w : ℝ => z 1 + (w : ℂ) - z 0) (𝓝[>] 0) (𝓝 (z 1 - z 0)) := by
      have : Continuous fun w : ℝ => z 1 + (w : ℂ) - z 0 := by fun_prop
      have h2 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using h2
    exact tendsto_const_nhds.mul (h1.cpow tendsto_const_nhds hz)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw' : (0 : ℝ) < w := hw
  change _ = _ * ((z 1 - z 0) ^ a * (z 1 + w - z 0) ^ b * (z 1 + w - z 1) ^ c)
  rw [exp_neg_log_smul hw', add_sub_cancel_left, mul_comm _ ((w : ℂ) ^ c), inv_mul_cancel_left₀]
  exact fun h => hw'.ne' (Complex.ofReal_eq_zero.1 ((Complex.cpow_eq_zero_iff _ _).1 h).1)

/-- With exponent `0` a continuous function tends to its value at the configuration in which the
`i`-th point is doubled. -/
theorem continuous {n : ℕ} (i : Fin n) {G : (Fin (n + 1) → ℂ) → ℂ} (hG : Continuous G) :
    IsCollisionLimit i (0 : ℂ) Set.univ G fun z => G (z ∘ i.predAbove) := by
  intro z _
  have h1 : (i.succ.insertNth (z i) z : Fin (n + 1) → ℂ) = z ∘ i.predAbove := by
    ext j
    refine Fin.succAboveCases i.succ ?_ (fun k => ?_) j
    · simp
    · rw [Fin.insertNth_apply_succAbove, Function.comp_apply]
      rcases le_or_gt k i with h | h
      · rw [Fin.succAbove_succ_of_le _ _ h, Fin.predAbove_castSucc_of_le _ _ h]
      · rw [Fin.succAbove_succ_of_lt _ _ h, Fin.predAbove_succ_of_le _ _ h.le]
  have h2 : Continuous fun w : ℝ => G (i.succ.insertNth (z i + w) z) := by
    refine hG.comp (continuous_pi fun j => ?_)
    refine Fin.succAboveCases i.succ ?_ (fun k => ?_) j
    · simp only [Fin.insertNth_apply_same]
      fun_prop
    · simp only [Fin.insertNth_apply_succAbove]
      fun_prop
  have h3 := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simpa [h1] using h3

/-- The asymptotic behaviour `G(z) ∼ z ^ A` as `z → 0` of the distinguished solution of the reduced
equation, which means `G(z) = f(z) z ^ A` for a continuous function `f` with `f(0) = 1`: the
regularised limit, with the power on the right, is `1`. -/
theorem asymptotic {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (a : A)
    {f : ℂ → A} (hf : ContinuousAt f 0) (h0 : f 0 = 1) :
    IsCollisionLimit (0 : Fin 1) (MulOpposite.op a) Set.univ
      (fun z : Fin 2 → ℂ => f (z 1 - z 0) * NormedSpace.exp (Complex.log (z 1 - z 0) • a))
      (fun _ => 1) := by
  intro z _
  have h1 : Tendsto (fun w : ℝ => f w) (𝓝[>] 0) (𝓝 1) := by
    rw [← h0]
    refine Tendsto.comp hf ?_
    have h2 := (Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h2
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw' : (0 : ℝ) < w := hw
  have : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  change _ = _ • (f (z 0 + w - z 0) * NormedSpace.exp (Complex.log (z 0 + w - z 0) • a))
  rw [add_sub_cancel_left, ← MulOpposite.op_smul, NormedSpace.exp_op, op_smul_eq_mul,
    ← Complex.ofReal_log hw'.le, mul_assoc,
    ← NormedSpace.exp_add_of_commute (((Commute.refl a).smul_left _).smul_right _), ← add_smul,
    add_neg_cancel, zero_smul, NormedSpace.exp_zero, mul_one]

/-- The regularised limit is unique. -/
theorem unique {A M : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A] [IsTopologicalRing A]
    [AddCommGroup M] [Module A M] [TopologicalSpace M] [T2Space M] {n : ℕ} {i : Fin n} {T : A}
    {U : Set (Fin n → ℂ)} {G : (Fin (n + 1) → ℂ) → M} {G₁ G₂ : (Fin n → ℂ) → M}
    (h₁ : IsCollisionLimit i T U G G₁) (h₂ : IsCollisionLimit i T U G G₂) : Set.EqOn G₁ G₂ U :=
  fun z hz => tendsto_nhds_unique (h₁ z hz) (h₂ z hz)

/-- The constant function `1` has no regularised limit with exponent `1`. -/
theorem not_exists (G' : (Fin 1 → ℂ) → ℂ) :
    ¬ IsCollisionLimit (0 : Fin 1) (1 : ℂ) Set.univ (fun _ : Fin 2 → ℂ => 1) G' := by
  intro h
  have h1 := (h 0 trivial).norm
  have h2 : Tendsto (fun w : ℝ => w⁻¹) (𝓝[>] 0) (𝓝 ‖G' 0‖) := by
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw' : (0 : ℝ) < w := hw
    rw [exp_neg_log_smul hw', Complex.cpow_one, smul_eq_mul, mul_one, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg hw'.le]
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_inv_nhdsGT_zero _ h2

end Published2.KZ.CollisionLimitSanity
