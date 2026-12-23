import Canon.Published2.ConvergentSeries
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Basic

/-!
# Tests for convergent series in two variables as series in one of them

The subalgebra `ℂ{x}` consists of the series whose derivative by `y` vanishes, and its elements are
the germs of the functions that are analytic at `0`. The inclusion of `ℂ{x}[y]` is injective, and
its image consists of the series whose degree in `y` is bounded.
-/

namespace Published2.ConvergentSeries.Tests

open Filter MvPowerSeries Topology

/-- The variable `x` is a series in `x`. -/
theorem x_mem : PlaneCurve.X 0 ∈ seriesInX := fun d hd => by
  classical
  refine (coeff_X d 0).trans (if_neg fun h => hd ?_)
  rw [h, Finsupp.single_apply, if_neg (by decide)]

/-- The variable `y` is not a series in `x`. -/
theorem y_notMem : PlaneCurve.X 1 ∉ seriesInX := fun h => by
  classical
  have h1 := h (Finsupp.single 1 1) (by simp)
  rw [show ((PlaneCurve.X 1 : PlaneCurve.convergentSeries) : MvPowerSeries (Fin 2) ℂ) =
    MvPowerSeries.X 1 from rfl, coeff_X, if_pos rfl] at h1
  exact one_ne_zero h1

/-- The series in `x` are those with derivative zero in the direction of `y`. -/
theorem mem_seriesInX_iff (f : PlaneCurve.convergentSeries) :
    f ∈ seriesInX ↔ PlaneCurve.partialDeriv 1 f = 0 := by
  have key : PlaneCurve.partialDeriv 1 f = 0 ↔
      ∀ d : Fin 2 →₀ ℕ, coeff (d + Finsupp.single 1 1) f.1 * ((d 1 : ℂ) + 1) = 0 := by
    rw [← Subtype.coe_inj, MvPowerSeries.ext_iff]
    refine forall_congr' fun d => ?_
    rw [PlaneCurve.partialDeriv, MvPowerSeries.coeff_pderiv]
    rfl
  rw [key]
  refine ⟨fun h d => ?_, fun h d hd => ?_⟩
  · rw [h _ (by simp), zero_mul]
  · have h1 := h (d - Finsupp.single 1 1)
    rw [tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hd))] at h1
    exact (mul_eq_zero.1 h1).resolve_right (Nat.cast_add_one_ne_zero _)

theorem hasFPowerSeriesAt_tsum {c : ℕ → ℂ} {r C : ℝ} (hr : 0 < r) (hC : ∀ n, ‖c n‖ * r ^ n ≤ C) :
    HasFPowerSeriesAt (fun z => ∑' n, c n * z ^ n) (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
  refine hasFPowerSeriesAt_iff.2 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with z hz
  rw [mem_ball_zero_iff] at hz
  have hs : Summable fun n => c n * z ^ n := by
    refine Summable.of_norm_bounded (g := fun n => C * (‖z‖ / r) ^ n)
      ((summable_geometric_of_lt_one (by positivity) ((div_lt_one hr).2 hz)).mul_left C)
      fun n => ?_
    rw [norm_mul, norm_pow, div_pow, mul_div_assoc', le_div_iff₀ (by positivity), mul_right_comm]
    exact mul_le_mul_of_nonneg_right (hC n) (by positivity)
  simp only [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, zero_add]
  exact (hs.hasSum).congr_fun fun n => mul_comm _ _

/-- The value of a series in `x` at `(a, b)` is the sum of its terms at `a`. -/
theorem eval_of_mem {f : PlaneCurve.convergentSeries} (hf : f ∈ seriesInX) (a b : ℂ) :
    PlaneCurve.eval f a b = ∑' n, coeff (Finsupp.single 0 n) f.1 * a ^ n := by
  rw [PlaneCurve.eval, ← (Finsupp.single_injective 0).tsum_eq]
  · exact tsum_congr fun n => by simp
  · intro d hd
    have h : d 1 = 0 := by
      by_contra h
      exact hd (by simp [hf d h])
    exact ⟨d 0, Finsupp.ext fun i => by fin_cases i <;> simp [h]⟩

theorem hasFPowerSeriesAt_eval_left {f : PlaneCurve.convergentSeries} (hf : f ∈ seriesInX) :
    HasFPowerSeriesAt (fun a => PlaneCurve.eval f a 0)
      (FormalMultilinearSeries.ofScalars ℂ fun n => coeff (Finsupp.single 0 n) f.1) 0 := by
  obtain ⟨r, hr, C, hC⟩ := f.2
  simp only [eval_of_mem hf]
  exact hasFPowerSeriesAt_tsum hr fun n => by simpa using hC (Finsupp.single 0 n)

/-- The series in `x` are the germs of analytic functions of one variable. -/
theorem existsUnique_series {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) :
    ∃! f : seriesInX, ∀ᶠ a in 𝓝 0, PlaneCurve.eval f a 0 = u a := by
  have hp := hu.hasFPowerSeriesAt
  set c : ℕ → ℂ := fun n => iteratedDeriv n u 0 / n.factorial
  obtain ⟨r, hr, hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.radius_pos
  obtain ⟨C, -, hC⟩ := FormalMultilinearSeries.norm_mul_pow_le_of_lt_radius _ hr'
  simp only [FormalMultilinearSeries.ofScalars_norm] at hC
  let F : MvPowerSeries (Fin 2) ℂ := fun d => if d 1 = 0 then c (d 0) else 0
  have hF (d : Fin 2 →₀ ℕ) : coeff d F = if d 1 = 0 then c (d 0) else 0 := rfl
  have hconv : F ∈ PlaneCurve.convergentSeries := by
    refine ⟨r, ENNReal.coe_pos.1 hr, C, fun d => ?_⟩
    rw [hF]
    split_ifs with h
    · rw [h, add_zero]
      exact hC _
    · rw [norm_zero, zero_mul]
      exact (by positivity : 0 ≤ ‖c 0‖ * (r : ℝ) ^ 0).trans (hC 0)
  have hmem : (⟨F, hconv⟩ : PlaneCurve.convergentSeries) ∈ seriesInX := fun d hd =>
    (hF d).trans (if_neg hd)
  refine ⟨⟨⟨F, hconv⟩, hmem⟩, ?_, fun f hf => ?_⟩
  · filter_upwards [hasFPowerSeriesAt_iff.1 hp] with a ha
    rw [zero_add] at ha
    rw [eval_of_mem hmem, ← ha.tsum_eq]
    refine tsum_congr fun n => ?_
    rw [hF, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm]
    simp
  · have h1 := ((hasFPowerSeriesAt_eval_left f.2).congr hf).eq_formalMultilinearSeries hp
    refine Subtype.ext (Subtype.ext (MvPowerSeries.ext fun d => ?_))
    rcases eq_or_ne (d 1) 0 with h | h
    · have h2 := congrArg (fun p => p.coeff (d 0)) h1
      simp only [FormalMultilinearSeries.coeff_ofScalars] at h2
      rw [hF, if_pos h, ← h2]
      have hd : d = Finsupp.single 0 (d 0) := Finsupp.ext fun i => by fin_cases i <;> simp [h]
      exact congrArg (fun e => coeff e f.1.1) hd
    · exact (f.2 d h).trans (hmem d h).symm

/-- The coefficient of `xᵃyᵇ` in the image of a polynomial in `y` is that of `xᵃ` in its
coefficient at `yᵇ`. -/
theorem coeff_polynomialInY (p : Polynomial seriesInX) (d : Fin 2 →₀ ℕ) :
    coeff d (polynomialInY p).1 = coeff (Finsupp.single 0 (d 0)) (p.coeff (d 1)).1.1 := by
  classical
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add]
    exact (map_add (coeff d) _ _).trans ((congrArg₂ (· + ·) hp hq).trans (map_add _ _ _).symm)
  | monomial n f =>
    have h1 : (polynomialInY (Polynomial.monomial n f)).1 =
        f.1.1 * MvPowerSeries.monomial (Finsupp.single 1 n) 1 := by
      rw [polynomialInY, Polynomial.aeval_monomial, ← MvPowerSeries.X_pow_eq]
      rfl
    rw [h1, coeff_mul_monomial, mul_one, Polynomial.coeff_monomial]
    rcases lt_trichotomy n (d 1) with h | h | h
    · rw [if_neg h.ne, if_pos (Finsupp.single_le_iff.2 h.le), f.2 _ (by simp; omega)]
      rfl
    · rw [if_pos h, if_pos (Finsupp.single_le_iff.2 h.le)]
      exact congrArg (fun e => coeff e f.1.1)
        (Finsupp.ext fun i => by fin_cases i <;> simp [h])
    · rw [if_neg h.ne', if_neg fun h' => (Finsupp.single_le_iff.1 h').not_gt h]
      rfl

/-- The inclusion of `ℂ{x}[y]` in `ℂ{x, y}` is injective. -/
theorem polynomialInY_injective : Function.Injective polynomialInY := fun p q h => by
  refine Polynomial.ext fun n => Subtype.ext (Subtype.ext (MvPowerSeries.ext fun d => ?_))
  rcases eq_or_ne (d 1) 0 with hd | hd
  · have h1 := congrArg (fun f => coeff (d + Finsupp.single 1 n) f.1) h
    simp only [coeff_polynomialInY] at h1
    have e : Finsupp.single 0 (d 0) = d := Finsupp.ext fun i => by fin_cases i <;> simp [hd]
    simpa [hd, e] using h1
  · rw [(p.coeff n).2 d hd, (q.coeff n).2 d hd]

/-- The polynomials in `y` are the series with bounded degree in `y`. -/
theorem mem_range_polynomialInY (f : PlaneCurve.convergentSeries) :
    f ∈ polynomialInY.range ↔ ∃ n, ∀ d : Fin 2 →₀ ℕ, n < d 1 → coeff d f.1 = 0 := by
  refine ⟨?_, fun ⟨n, hn⟩ => ?_⟩
  · rintro ⟨p, rfl⟩
    refine ⟨p.natDegree, fun d hd => (coeff_polynomialInY p d).trans ?_⟩
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hd]
    rfl
  · obtain ⟨r, hr, C, hC⟩ := f.2
    let F (k : ℕ) : MvPowerSeries (Fin 2) ℂ := fun d =>
      if d 1 = 0 then coeff (d + Finsupp.single 1 k) f.1 else 0
    have hF (k : ℕ) (d : Fin 2 →₀ ℕ) :
      coeff d (F k) = if d 1 = 0 then coeff (d + Finsupp.single 1 k) f.1 else 0 := rfl
    have hconv (k : ℕ) : F k ∈ PlaneCurve.convergentSeries := by
      have hC' (d : Fin 2 →₀ ℕ) :
          ‖coeff (d + Finsupp.single 1 k) f.1‖ * r ^ (d 0 + d 1) ≤ C / r ^ k := by
        have h := hC (d + Finsupp.single 1 k)
        rw [show (d + Finsupp.single 1 k : Fin 2 →₀ ℕ) 0 + (d + Finsupp.single 1 k : Fin 2 →₀ ℕ) 1 =
          d 0 + d 1 + k by simp [add_assoc], pow_add, ← mul_assoc] at h
        exact (le_div_iff₀ (by positivity)).2 h
      refine ⟨r, hr, C / r ^ k, fun d => ?_⟩
      rw [hF]
      split_ifs
      · exact hC' d
      · rw [norm_zero, zero_mul]
        exact (by positivity : 0 ≤ ‖coeff (d + Finsupp.single 1 k) f.1‖ * r ^ (d 0 + d 1)).trans
          (hC' d)
    let G (k : ℕ) : seriesInX := ⟨⟨F k, hconv k⟩, fun d hd => (hF k d).trans (if_neg hd)⟩
    refine ⟨∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (G k), Subtype.ext ?_⟩
    refine MvPowerSeries.ext fun d => (coeff_polynomialInY _ d).trans ?_
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · refine (hF _ _).trans ((if_pos (by simp)).trans (congrArg (fun e => coeff e f.1) ?_))
      exact Finsupp.ext fun i => by fin_cases i <;> simp
    · exact (hn d (by simpa using h)).symm

end Published2.ConvergentSeries.Tests
