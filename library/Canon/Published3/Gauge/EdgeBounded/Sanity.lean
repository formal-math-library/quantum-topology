/-
Tests for weighted bounds near the boundary.
-/
import Canon.Published3.Gauge.EdgeBounded
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for `Published3.KapustinWitten.IsEdgeBounded`

* The function `y^r` has the weight `r` up to every order; near the boundary it has the weights
  `s ≤ r` alone.
* A derivative loses one order and one power of `y`.
* The function `sin (1 / y)` is bounded, but it has the weight `0` only up to the order `0`.
* A bounded function that is not smooth for `y > 0` does not have the weight `0`.
-/

namespace Published3.KapustinWitten
namespace EdgeBoundedSanity

open _root_.KapustinWitten
open scoped ContDiff Topology

/-- Example: the function `y^s` has the weight `s` up to every order. -/
theorem isEdgeBounded_rpow (m : ℕ) (s : ℝ) :
    IsEdgeBounded m s Set.univ fun z => z 3 ^ s := by
  let L : Coord →L[ℝ] ℝ := ContinuousLinearMap.proj 3
  have hg : ContDiffOn ℝ ∞ (fun y : ℝ => y ^ s) (Set.Ioi 0) := fun y hy =>
    (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hy)).contDiffWithinAt
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun z =>
    (norm_le_pi_norm z 3).trans_eq (one_mul _).symm
  have hO : IsOpen (L ⁻¹' Set.Ioi 0) := isOpen_Ioi.preimage L.continuous
  refine ⟨hg.comp L.contDiff.contDiffOn fun z hz => hz.2,
    ∑ k ∈ Finset.range (m + 1), |(descPochhammer ℝ k).eval s|, fun k hk z _ hz => ?_⟩
  have h1 := L.iteratedFDerivWithin_comp_right (i := k) hg isOpen_Ioi.uniqueDiffOn hO.uniqueDiffOn
    (x := z) hz (mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen k hO hz, iteratedFDerivWithin_of_isOpen k isOpen_Ioi hz] at h1
  calc ‖iteratedFDeriv ℝ k (fun w : Coord => w 3 ^ s) z‖
      ≤ ‖iteratedFDeriv ℝ k (fun y : ℝ => y ^ s) (z 3)‖ * ∏ _i : Fin k, ‖L‖ :=
        (congrArg norm h1).le.trans (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _)
    _ ≤ ‖iteratedFDeriv ℝ k (fun y : ℝ => y ^ s) (z 3)‖ * 1 :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => hL)
          (norm_nonneg _)
    _ = |(descPochhammer ℝ k).eval s| * z 3 ^ (s - k) := by
        rw [mul_one, norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
          Real.iter_deriv_rpow_const, norm_mul, Real.norm_eq_abs,
          Real.norm_of_nonneg (Real.rpow_nonneg hz.le _)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Finset.single_le_sum
        (f := fun k => |(descPochhammer ℝ k).eval s|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hk))) (Real.rpow_nonneg hz.le _)

/-- Property: near the boundary the function `y^r` has the weights `s ≤ r` alone. -/
theorem isEdgeBounded_rpow_iff (m : ℕ) (r s : ℝ) :
    IsEdgeBounded m s {z | z 3 < 1} (fun z => z 3 ^ r) ↔ s ≤ r := by
  constructor
  · rintro ⟨-, C, hC⟩
    by_contra! h
    have h1 : ∀ᶠ y : ℝ in 𝓝[>] 0, y ^ (r - s) ≤ C := by
      filter_upwards [Ioo_mem_nhdsGT one_pos] with y hy
      have h2 := hC 0 (Nat.zero_le _) (fun _ => y) hy.2 hy.1
      rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (Real.rpow_nonneg hy.1.le _),
        Nat.cast_zero, sub_zero] at h2
      rw [Real.rpow_sub hy.1]
      exact (div_le_iff₀ (Real.rpow_pos_of_pos hy.1 _)).2 h2
    obtain ⟨y, h2, h3⟩ :=
      (((tendsto_rpow_neg_nhdsGT_zero (sub_neg.2 h)).eventually_gt_atTop C).and h1).exists
    exact h2.not_ge h3
  · intro h
    obtain ⟨hf, C, hC⟩ := isEdgeBounded_rpow m r
    exact ⟨hf.mono (Set.inter_subset_inter_left _ (Set.subset_univ _)), |C|, fun k hk z hz h0 =>
      (hC k hk z trivial h0).trans (mul_le_mul (le_abs_self C)
        (Real.rpow_le_rpow_of_exponent_ge h0 (le_of_lt hz) (by linarith))
        (Real.rpow_nonneg h0.le _) (abs_nonneg C))⟩

/-- Non-example: the constant `1` does not have the weight `1`: it does not vanish at the
boundary. -/
theorem not_isEdgeBounded_one (m : ℕ) : ¬ IsEdgeBounded m 1 Set.univ fun _ => (1 : ℝ) := by
  rintro ⟨-, C, hC⟩
  have hpos : 0 < (|C| + 1)⁻¹ := by positivity
  have h := hC 0 (Nat.zero_le _) (fun _ => (|C| + 1)⁻¹) trivial hpos
  rw [norm_iteratedFDeriv_zero, norm_one, Nat.cast_zero, sub_zero, Real.rpow_one,
    ← div_eq_mul_inv, one_le_div (by positivity)] at h
  linarith [le_abs_self C]

/-- Property: the derivative of a function of the weight `s` up to the order `m + 1` has the weight
`s - 1` up to the order `m`. -/
theorem IsEdgeBounded.fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} {s : ℝ}
    {S : Set Coord} {f : Coord → E} (hS : IsOpen (S ∩ {z | 0 < z 3}))
    (h : IsEdgeBounded (m + 1) s S f) : IsEdgeBounded m (s - 1) S (fderiv ℝ f) := by
  obtain ⟨hf, C, hC⟩ := h
  refine ⟨hf.fderiv_of_isOpen hS (mod_cast le_top), C, fun k hk z hz h0 => ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  refine (hC (k + 1) (by omega) z hz h0).trans_eq ?_
  rw [Nat.cast_succ, sub_sub, add_comm (k : ℝ)]

/-- Non-example: the function `sin (1 / y)` is bounded, but not with its derivative along
`y ∂_y`. -/
theorem isEdgeBounded_sin_inv_iff (m : ℕ) :
    IsEdgeBounded m 0 Set.univ (fun z => Real.sin (z 3)⁻¹) ↔ m = 0 := by
  constructor
  · rintro ⟨-, C, hC⟩
    by_contra hm
    obtain ⟨n, hn⟩ := exists_nat_gt C
    have hpi := Real.two_le_pi
    have hp : (0 : ℝ) < (n + 1 : ℕ) * (2 * Real.pi) := by positivity
    set y : ℝ := ((n + 1 : ℕ) * (2 * Real.pi))⁻¹ with hy
    have hy0 : 0 < y := inv_pos.2 hp
    have h := hC 1 (Nat.one_le_iff_ne_zero.2 hm) (fun _ => y) trivial hy0
    have hd : HasFDerivAt (fun z : Coord => Real.sin (z 3)⁻¹)
        ((Real.cos y⁻¹ * -(y ^ 2)⁻¹) • (ContinuousLinearMap.proj 3 : Coord →L[ℝ] ℝ))
        (fun _ => y) :=
      HasDerivAt.comp_hasFDerivAt (h₂ := fun y : ℝ => Real.sin y⁻¹) (fun _ => y)
        ((Real.hasDerivAt_sin _).comp y (hasDerivAt_inv hy0.ne'))
        (ContinuousLinearMap.proj 3 : Coord →L[ℝ] ℝ).hasFDerivAt
    have hcos : Real.cos y⁻¹ = 1 := by
      rw [hy, inv_inv]
      exact Real.cos_nat_mul_two_pi _
    have hle : (y ^ 2)⁻¹ ≤ C * y⁻¹ := by
      have h1 : ‖fderiv ℝ (fun z : Coord => Real.sin (z 3)⁻¹) (fun _ => y) (fun _ => 1)‖ ≤
          C * y⁻¹ := by
        refine ((ContinuousLinearMap.le_opNorm _ _).trans ?_).trans (h.trans_eq ?_)
        · rw [norm_iteratedFDeriv_one]
          simp
        · simp [Real.rpow_neg_one]
      rw [hd.fderiv, hcos] at h1
      simpa [abs_of_pos hy0] using h1
    have h2 : y⁻¹ ≤ C := by
      have h3 := mul_le_mul_of_nonneg_right hle hy0.le
      rwa [mul_assoc, inv_mul_cancel₀ hy0.ne', mul_one, sq, mul_inv, mul_assoc,
        inv_mul_cancel₀ hy0.ne', mul_one] at h3
    rw [hy, inv_inv] at h2
    push_cast at h2
    nlinarith
  · rintro rfl
    refine ⟨fun z hz => ?_, 1, fun k hk z _ hz => ?_⟩
    · exact (Real.contDiff_sin.contDiffAt.comp z (contDiffAt_inv ℝ (ne_of_gt hz.2) |>.comp z
        (contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffAt)).contDiffWithinAt
    · obtain rfl : k = 0 := Nat.le_zero.1 hk
      rw [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero, Real.rpow_zero, mul_one]
      exact Real.abs_sin_le_one _

/-- Non-example: the function `|y - 1|` is bounded for `0 < y < 2`, but it is not smooth. -/
theorem not_isEdgeBounded_abs :
    ¬ IsEdgeBounded 0 0 {z | 0 < z 3 ∧ z 3 < 2} fun z => |z 3 - 1| := by
  rintro ⟨hf, -⟩
  let c : ℝ → Coord := fun x _ => 1 + x
  have hc : ContDiff ℝ ∞ c := contDiff_pi.2 fun _ => contDiff_const.add contDiff_id
  have hO : IsOpen ({z : Coord | 0 < z 3 ∧ z 3 < 2} ∩ {z | 0 < z 3}) :=
    ((isOpen_lt continuous_const (continuous_apply 3)).inter
      (isOpen_lt (continuous_apply 3) continuous_const)).inter
        (isOpen_lt continuous_const (continuous_apply 3))
  have h0 : c 0 ∈ {z : Coord | 0 < z 3 ∧ z 3 < 2} ∩ {z | 0 < z 3} := by norm_num [c]
  have h := (((hf.contDiffAt (hO.mem_nhds h0)).comp 0 hc.contDiffAt).differentiableAt (by simp))
  exact not_differentiableAt_abs_zero (h.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => by simp [c]))

end EdgeBoundedSanity
end Published3.KapustinWitten
