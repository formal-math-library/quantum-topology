import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Expansions of integrals of families holomorphic near zero

Let `F t u` be holomorphic in `t` for `‖t‖ D(u) < 1` and bounded there by `b(u)`, where all the
functions `b Dʲ` are integrable.  An integrand that is bounded by `b` and agrees with `F t` to
order `M` where `‖t‖ D(u) ≤ 1 / 2` then has the expansion of `F` to that order: the integrals
of the Taylor coefficients give the expansion of its integral in powers of `t`, although the
discs shrink as `D` grows.

## Main definitions

* `VolumeConjecture.Expansion.taylorCoeff F k u`: the Taylor coefficient in the parameter.

## Main results

* `VolumeConjecture.Expansion.norm_integral_sub_sum_le`: the expansion of the integral.
* `VolumeConjecture.Expansion.exists_coeff_of_forall_order`: expansions of every order have common
  coefficients.
-/

noncomputable section

open Filter Topology Asymptotics MeasureTheory Metric Finset
open scoped Nat

namespace VolumeConjecture.Expansion

/-- An expansion that is smaller than its first omitted power has zero coefficients. -/
theorem eq_zero_of_sum_isBigO {ι : Type*} {l : Filter ι} [l.NeBot] {ε : ι → ℂ}
    (hε : Tendsto ε l (𝓝 0))
    (hne : ∀ᶠ m in l, ε m ≠ 0) :
    ∀ {n : ℕ} {c : ℕ → ℂ}, (fun m => ∑ i ∈ range n, c i * ε m ^ i) =O[l] (fun m => ε m ^ n) →
      ∀ i < n, c i = 0 := by
  intro n
  induction n with
  | zero => intro c _ i hi; omega
  | succ n ih =>
    intro c h i hi
    have e : ∀ m, ∑ i ∈ range (n + 1), c i * ε m ^ i =
        c 0 + ε m * ∑ i ∈ range n, c (i + 1) * ε m ^ i := fun m => by
      rw [sum_range_succ', mul_sum, add_comm, pow_zero, mul_one]
      exact congrArg _ (sum_congr rfl fun i _ => by ring)
    simp only [e] at h
    have hS : Tendsto (fun m => c 0 + ε m * ∑ i ∈ range n, c (i + 1) * ε m ^ i) l
        (𝓝 (c 0)) := by
      have := (hε.mul (tendsto_finsetSum (range n) fun i _ => (hε.pow i).const_mul (c (i + 1))))
      simpa using this.const_add (c 0)
    have h0 : c 0 = 0 := tendsto_nhds_unique hS
      (h.trans_tendsto (by simpa using hε.pow (n + 1)))
    cases i with
    | zero => exact h0
    | succ i =>
      refine ih (c := fun i => c (i + 1)) ?_ i (by omega)
      obtain ⟨C, hC⟩ := h.bound
      refine IsBigO.of_bound C ?_
      filter_upwards [hC, hne] with m hm hm'
      rw [h0, zero_add, norm_mul, pow_succ', norm_mul, mul_left_comm] at hm
      exact le_of_mul_le_mul_left hm (norm_pos_iff.2 hm')

/-- Expansions of every order are truncations of one expansion. -/
theorem exists_coeff_of_forall_order {ι : Type*} {l : Filter ι} [l.NeBot] {ε u : ι → ℂ}
    (hε : Tendsto ε l (𝓝 0))
    (hne : ∀ᶠ m in l, ε m ≠ 0)
    (h : ∀ n, ∃ a : ℕ → ℂ, (fun m => u m - ∑ i ∈ range n, a i * ε m ^ i) =O[l]
      fun m => ε m ^ n) :
    ∃ a : ℕ → ℂ, ∀ n, (fun m => u m - ∑ i ∈ range n, a i * ε m ^ i) =O[l]
      fun m => ε m ^ n := by
  choose A hA using h
  have hsucc : ∀ n, (fun m => u m - ∑ i ∈ range n, A (n + 1) i * ε m ^ i) =O[l]
      fun m => ε m ^ n := fun n => by
    have h1 : (fun m => ε m ^ (n + 1)) =O[l] fun m => ε m ^ n := by
      simpa [pow_succ'] using ((hε.isBigO_one ℂ).mul (isBigO_refl (fun m => ε m ^ n) l))
    have h2 : (fun m => A (n + 1) n * ε m ^ n) =O[l] fun m => ε m ^ n :=
      (isBigO_refl (fun m => ε m ^ n) l).const_mul_left _
    exact (((hA (n + 1)).trans h1).add h2).congr_left fun m => by rw [sum_range_succ]; ring
  have heq : ∀ n, ∀ i < n, A n i = A (n + 1) i := fun n i hi => by
    refine sub_eq_zero.1 (eq_zero_of_sum_isBigO hε hne (c := fun i => A n i - A (n + 1) i) ?_ i hi)
    exact ((hsucc n).sub (hA n)).congr_left fun m => by
      simp only [sub_mul, sum_sub_distrib]; ring
  refine ⟨fun i => A (i + 1) i, fun n => (hA n).congr_left fun m => ?_⟩
  refine congrArg _ (sum_congr rfl fun i hi => congrArg (· * _) ?_)
  obtain ⟨j, rfl⟩ : ∃ j, n = i + 1 + j := ⟨n - (i + 1), by have := mem_range.1 hi; omega⟩
  clear hi
  induction j with
  | zero => rfl
  | succ j ih => exact ((heq _ i (by omega)).symm.trans ih : _)

variable {α : Type*}

/-- The Taylor coefficient at `0` of a family in its parameter. -/
def taylorCoeff (F : ℂ → α → ℂ) (k : ℕ) (u : α) : ℂ :=
  (k ! : ℂ)⁻¹ * iteratedDeriv k (F · u) 0

variable {F : ℂ → α → ℂ} {b D : α → ℝ}

/-- Cauchy's bound for the coefficients. -/
theorem norm_taylorCoeff_le {u : α} (hD : 0 < D u)
    (hd : DiffContOnCl ℂ (F · u) (ball 0 (D u)⁻¹)) (hb : ∀ t, ‖t‖ ≤ (D u)⁻¹ → ‖F t u‖ ≤ b u)
    (k : ℕ) : ‖taylorCoeff F k u‖ ≤ b u * D u ^ k := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (inv_pos.2 hD) hd
    fun z hz => hb z (mem_sphere_zero_iff_norm.1 hz).le
  rw [taylorCoeff, norm_mul, norm_inv, Complex.norm_natCast,
    inv_mul_le_iff₀ (by exact_mod_cast k.factorial_pos)]
  refine h.trans_eq ?_
  rw [inv_pow, div_inv_eq_mul, mul_assoc]

/-- Taylor's formula on half the disc. -/
theorem norm_sub_taylor_le {u : α} (hD : 0 < D u)
    (hd : DiffContOnCl ℂ (F · u) (ball 0 (D u)⁻¹)) (hb : ∀ t, ‖t‖ ≤ (D u)⁻¹ → ‖F t u‖ ≤ b u)
    {t : ℂ} (ht : ‖t‖ * D u ≤ 1 / 2) (M : ℕ) :
    ‖F t u - ∑ k ∈ range M, taylorCoeff F k u * t ^ k‖ ≤ 2 * (b u * (‖t‖ * D u) ^ M) := by
  have hsum : HasSum (fun k => taylorCoeff F k u * t ^ k) (F t u) := by
    have hmem : t ∈ ball (0 : ℂ) (D u)⁻¹ := by
      rw [mem_ball_zero_iff, ← one_div, lt_div_iff₀ hD]
      linarith
    refine (Complex.hasSum_taylorSeries_on_ball hd.differentiableOn hmem).congr_fun fun k => ?_
    simp only [taylorCoeff, sub_zero, smul_eq_mul]
    ring
  have hgeo : HasSum (fun j => b u * (‖t‖ * D u) ^ M * (‖t‖ * D u) ^ j)
      (b u * (‖t‖ * D u) ^ M * (1 - ‖t‖ * D u)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
  refine (((hasSum_nat_add_iff' M).2 hsum).norm_le_of_bounded hgeo fun j => ?_).trans ?_
  · rw [norm_mul, norm_pow]
    refine (mul_le_mul_of_nonneg_right (norm_taylorCoeff_le hD hd hb _) (by positivity)).trans_eq ?_
    ring
  · have hb0 : 0 ≤ b u := (norm_nonneg _).trans (hb 0 (by simp; positivity))
    rw [mul_comm 2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (inv_le_comm₀ (by linarith) two_pos).2 (by linarith)

/-- The coefficients are measurable, being limits of the difference quotients of all orders. -/
theorem aestronglyMeasurable_taylorCoeff [TopologicalSpace α] [MeasurableSpace α]
    [BorelSpace α] {μ : Measure α} (hD : ∀ u, 1 ≤ D u)
    (hDc : Continuous D) (hd : ∀ u, DiffContOnCl ℂ (F · u) (ball 0 (D u)⁻¹))
    (hb : ∀ u t, ‖t‖ ≤ (D u)⁻¹ → ‖F t u‖ ≤ b u)
    (hc : ∀ t, t ≠ 0 → ContinuousOn (F t) {u | ‖t‖ * D u ≤ 1 / 2}) (k : ℕ) :
    AEStronglyMeasurable (taylorCoeff F k) μ := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  set ε : ℕ → ℂ := fun m => ((m : ℂ) + 1)⁻¹
  have hε : ∀ m, ‖ε m‖ = ((m : ℝ) + 1)⁻¹ := fun m => by
    rw [norm_inv, show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    push_cast
    ring
  have hmeas : ∀ m, AEStronglyMeasurable (fun u => (ε m ^ k)⁻¹ *
      ({u | ‖ε m‖ * D u ≤ 1 / 2}.indicator (F (ε m)) u -
        ∑ i ∈ range k, taylorCoeff F i u * ε m ^ i)) μ := fun m => by
    have hs : MeasurableSet {u | ‖ε m‖ * D u ≤ 1 / 2} :=
      (isClosed_le (by fun_prop) continuous_const).measurableSet
    exact ((((aestronglyMeasurable_indicator_iff hs).2
      ((hc (ε m) (inv_ne_zero (Nat.cast_add_one_ne_zero m))).aestronglyMeasurable hs)).sub
      (Finset.aestronglyMeasurable_fun_sum _ fun i hi =>
        (ih i (mem_range.1 hi)).mul_const _)).const_mul _)
  refine aestronglyMeasurable_of_tendsto_ae atTop hmeas (Eventually.of_forall fun u => ?_)
  have hu : 0 < D u := one_pos.trans_le (hD u)
  have hlim : Tendsto (fun m => ‖ε m‖) atTop (𝓝 0) := by
    simpa only [hε, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
    norm_nonneg _) ?_ (by simpa using hlim.const_mul (2 * (b u * D u ^ (k + 1)))))
  filter_upwards [(hlim.mul_const (D u)).eventually_le_const
    (show 0 * D u < 1 / 2 by simp)] with m hm
  have hpos : 0 < ‖ε m‖ := by rw [hε]; positivity
  have hne : ε m ^ k ≠ 0 := pow_ne_zero _ (norm_pos_iff.1 hpos)
  have ht := norm_sub_taylor_le hu (hd u) (hb u) hm (k + 1)
  rw [sum_range_succ, ← sub_sub] at ht
  rw [Set.indicator_of_mem (show u ∈ {u | ‖ε m‖ * D u ≤ 1 / 2} from hm),
    show ∀ x : ℂ, (ε m ^ k)⁻¹ * x - taylorCoeff F k u =
      (ε m ^ k)⁻¹ * (x - taylorCoeff F k u * ε m ^ k) from fun x => by field_simp,
    norm_mul, norm_inv, norm_pow, inv_mul_le_iff₀ (pow_pos hpos k)]
  exact ht.trans_eq (by ring)

/-- The coefficients are integrable. -/
theorem integrable_taylorCoeff [TopologicalSpace α] [MeasurableSpace α]
    [BorelSpace α] {μ : Measure α} (hD : ∀ u, 1 ≤ D u)
    (hDc : Continuous D) (hd : ∀ u, DiffContOnCl ℂ (F · u) (ball 0 (D u)⁻¹))
    (hb : ∀ u t, ‖t‖ ≤ (D u)⁻¹ → ‖F t u‖ ≤ b u)
    (hc : ∀ t, t ≠ 0 → ContinuousOn (F t) {u | ‖t‖ * D u ≤ 1 / 2})
    (hint : ∀ j : ℕ, Integrable (fun u => b u * D u ^ j) μ) (k : ℕ) :
    Integrable (taylorCoeff F k) μ :=
  (hint k).mono' (aestronglyMeasurable_taylorCoeff hD hDc hd hb hc k)
    (Eventually.of_forall fun u =>
      norm_taylorCoeff_le (one_pos.trans_le (hD u)) (hd u) (hb u) k)

/-- An integrand dominated by `b` that agrees with `F t` to order `M` on half the discs has the
integrals of the Taylor coefficients as the coefficients of the expansion of its integral. -/
theorem norm_integral_sub_sum_le [TopologicalSpace α] [MeasurableSpace α]
    [BorelSpace α] {μ : Measure α} (hD : ∀ u, 1 ≤ D u)
    (hDc : Continuous D) (hd : ∀ u, DiffContOnCl ℂ (F · u) (ball 0 (D u)⁻¹))
    (hb : ∀ u t, ‖t‖ ≤ (D u)⁻¹ → ‖F t u‖ ≤ b u)
    (hc : ∀ t, t ≠ 0 → ContinuousOn (F t) {u | ‖t‖ * D u ≤ 1 / 2})
    (hint : ∀ j : ℕ, Integrable (fun u => b u * D u ^ j) μ) {M : ℕ} {t : ℂ} {C : ℝ} (hC : 0 ≤ C)
    {G : α → ℂ} (hG : AEStronglyMeasurable G μ) (hGb : ∀ u, ‖G u‖ ≤ b u)
    (hGF : ∀ u, ‖t‖ * D u ≤ 1 / 2 → ‖G u - F t u‖ ≤ C * (b u * (‖t‖ * D u) ^ M)) :
    ‖(∫ u, G u ∂μ) - ∑ k ∈ range M, (∫ u, taylorCoeff F k u ∂μ) * t ^ k‖ ≤
      (C + M + 2) * 2 ^ M * (∫ u, b u * D u ^ M ∂μ) * ‖t‖ ^ M := by
  have hGi : Integrable G μ := by
    refine (hint 0).mono' hG (Eventually.of_forall fun u => ?_)
    simpa using hGb u
  have hci := fun k => (integrable_taylorCoeff hD hDc hd hb hc hint k).mul_const (t ^ k)
  have e : (∫ u, G u ∂μ) - ∑ k ∈ range M, (∫ u, taylorCoeff F k u ∂μ) * t ^ k =
      ∫ u, (G u - ∑ k ∈ range M, taylorCoeff F k u * t ^ k) ∂μ := by
    rw [integral_sub hGi (integrable_finsetSum _ fun k _ => hci k),
      integral_finsetSum _ fun k _ => hci k]
    simp only [integral_mul_const]
  rw [e, mul_assoc _ (∫ u, b u * D u ^ M ∂μ), ← integral_mul_const, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (((hint M).mul_const _).const_mul _)
    (Eventually.of_forall fun u => ?_)
  have hu : 0 < D u := one_pos.trans_le (hD u)
  have hb0 : 0 ≤ b u := (norm_nonneg _).trans (hGb u)
  rw [mul_assoc (b u), ← mul_pow, mul_comm (D u)]
  set r := ‖t‖ * D u with hr
  have hr0 : 0 ≤ r := by positivity
  have h2 : (1 : ℝ) ≤ 2 ^ M := one_le_pow₀ one_le_two
  rcases le_total r (1 / 2) with h | h
  · calc _ = ‖(G u - F t u) + (F t u - ∑ k ∈ range M, taylorCoeff F k u * t ^ k)‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ C * (b u * r ^ M) + 2 * (b u * r ^ M) :=
          (norm_add_le _ _).trans (add_le_add (hGF u h) (norm_sub_taylor_le hu (hd u) (hb u) h M))
      _ ≤ _ := by
          rw [← add_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  · have hk : ∀ k ≤ M, b u * r ^ k ≤ 2 ^ M * (b u * r ^ M) := fun k hk => by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      have hj : (1 : ℝ) ≤ (2 * r) ^ j := one_le_pow₀ (by linarith)
      rw [show (2 : ℝ) ^ (k + j) * (b u * r ^ (k + j)) = b u * r ^ k * (2 ^ k * (2 * r) ^ j) by
        ring]
      exact le_mul_of_one_le_right (by positivity)
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hj)
    refine (norm_sub_le _ _).trans ?_
    calc ‖G u‖ + ‖∑ k ∈ range M, taylorCoeff F k u * t ^ k‖
        ≤ 2 ^ M * (b u * r ^ M) + ∑ _k ∈ range M, 2 ^ M * (b u * r ^ M) := by
          refine add_le_add ?_ (norm_sum_le_of_le _ fun k hk' => ?_)
          · simpa using (hGb u).trans (by simpa using hk 0 (Nat.zero_le _))
          · rw [norm_mul, norm_pow]
            refine (mul_le_mul_of_nonneg_right (norm_taylorCoeff_le hu (hd u) (hb u) k)
              (by positivity)).trans ?_
            rw [mul_assoc, ← mul_pow, mul_comm (D u)]
            exact hk k (mem_range.1 hk').le
      _ ≤ _ := by
          rw [sum_const, card_range, nsmul_eq_mul, mul_assoc _ ((2 : ℝ) ^ M)]
          have : 0 ≤ 2 ^ M * (b u * r ^ M) := by positivity
          nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]

end VolumeConjecture.Expansion

end
