import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Cutting a function off outside a ball about a point where it vanishes to first order

Times a bump of a given radius a function on a larger ball is one on the whole space, equal to it
on the ball, smoothly in the radius.  When it vanishes to first order at the centre its second
derivatives grow only by a constant factor.

## Main definitions

* `TangleGeneral.Higher.cutoff ρ g`: the function cut off at the radius `ρ`.

## Main results

* `TangleGeneral.Higher.cutoff_of_norm_le`, `contDiff_cutoff`: equality on the ball, smoothness.
* `TangleGeneral.Higher.exists_cutoff_bound`: the bound on the second derivatives.
-/

open Set Filter Metric
open scoped ContDiff Topology

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (V) in
/-- A bump which is one on the unit ball and vanishes outside that of radius two. -/
def unitCutoff : ContDiffBump (0 : V) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- **A function cut off outside a ball**: times the bump of the radius. -/
def cutoff (ρ : ℝ) (g : V → F) (v : V) : F :=
  unitCutoff V (ρ⁻¹ • v) • g v

/-- On the ball it is the function. -/
theorem cutoff_of_norm_le {ρ : ℝ} (hρ : 0 < ρ) (g : V → F) {v : V} (hv : ‖v‖ ≤ ρ) :
    cutoff ρ g v = g v := by
  have h : ρ⁻¹ • v ∈ closedBall (0 : V) 1 := by
    rwa [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le,
      inv_mul_le_iff₀ hρ, mul_one]
  rw [cutoff, (unitCutoff V).one_of_mem_closedBall h, one_smul]

/-- Outside twice the ball it vanishes. -/
theorem cutoff_of_le_norm {ρ : ℝ} (hρ : 0 < ρ) (g : V → F) {v : V} (hv : 2 * ρ ≤ ‖v‖) :
    cutoff ρ g v = 0 := by
  have h : (unitCutoff V).rOut ≤ dist (ρ⁻¹ • v) 0 := by
    show (2 : ℝ) ≤ _
    rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, le_inv_mul_iff₀ hρ]
    linarith
  rw [cutoff, (unitCutoff V).zero_of_le_dist h, zero_smul]

/-- **It is smooth** on the whole space, jointly in the parameters of the radius and function. -/
theorem contDiff_cutoff {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ρ : P → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (h0 : ∀ p, 0 < ρ p) {g : P → V → F}
    (hg : ∀ v p, ‖v‖ < 3 * ρ p → ContDiffAt ℝ ∞ (fun q : V × P ↦ g q.2 q.1) (v, p)) :
    ContDiff ℝ ∞ fun q : V × P ↦ cutoff (ρ q.2) (g q.2) q.1 := by
  refine contDiff_iff_contDiffAt.2 fun q ↦ ?_
  by_cases hq : ‖q.1‖ < 3 * ρ q.2
  · exact ((unitCutoff V).contDiff.comp (((hρ.comp contDiff_snd).inv fun r ↦ (h0 r.2).ne').smul
      contDiff_fst)).contDiffAt.smul (hg q.1 q.2 hq)
  · refine (contDiff_const (c := (0 : F))).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt ((continuous_const.mul (hρ.continuous.comp continuous_snd)))
      (continuous_norm.comp continuous_fst)).mem_nhds
        (show (2 : ℝ) * ρ q.2 < ‖q.1‖ by linarith [not_lt.1 hq, h0 q.2])] with r hr
    exact cutoff_of_le_norm (h0 r.2) _ (le_of_lt hr)

omit [FiniteDimensional ℝ V] in
/-- The norm of the second derivative is that of the iterated one. -/
theorem norm_fderiv_fderiv (f : V → F) (v : V) :
    ‖fderiv ℝ (fderiv ℝ f) v‖ = ‖iteratedFDeriv ℝ 2 f v‖ := by
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]

variable (V F) in
/-- **The second derivatives of a function cut off** where it vanishes to first order grow at
most by a constant factor. -/
theorem exists_cutoff_bound : ∃ C : ℝ, 0 < C ∧ ∀ (ρ B : ℝ) (g : V → F), 0 < ρ →
    ContDiffOn ℝ ∞ g (ball 0 (3 * ρ)) → g 0 = 0 → fderiv ℝ g 0 = 0 →
      (∀ w ∈ closedBall (0 : V) (2 * ρ), ‖fderiv ℝ (fderiv ℝ g) w‖ ≤ B) →
        ∀ v, ‖fderiv ℝ (fderiv ℝ (cutoff ρ g)) v‖ ≤ C * B := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  have hχ : ContDiff ℝ ∞ (unitCutoff V) := (unitCutoff V).contDiff
  obtain ⟨A, hA⟩ : ∃ A, ∀ i ≤ 2, ∀ u ∈ closedBall (0 : V) 2,
      ‖iteratedFDeriv ℝ i (unitCutoff V) u‖ ≤ A := by
    have h : ∀ i : ℕ, ∃ A, ∀ u ∈ closedBall (0 : V) 2, ‖iteratedFDeriv ℝ i (unitCutoff V) u‖ ≤ A :=
      fun i ↦ (isCompact_closedBall _ _).exists_bound_of_continuousOn
        (hχ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
    obtain ⟨a, ha⟩ := h 0
    obtain ⟨b, hb⟩ := h 1
    obtain ⟨c, hc⟩ := h 2
    refine ⟨max a (max b c), fun i hi u hu ↦ ?_⟩
    interval_cases i
    exacts [(ha u hu).trans (le_max_left _ _),
      (hb u hu).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hc u hu).trans ((le_max_right _ _).trans (le_max_right _ _))]
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 zero_le_two 0 (mem_closedBall_self zero_le_two))
  refine ⟨16 * A + 1, by positivity, fun ρ B g hρ hg hg0 hg1 hB v ↦ ?_⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (mem_closedBall_self (by positivity)))
  rcases lt_or_ge (2 * ρ) ‖v‖ with hv | hv
  · have he : cutoff ρ g =ᶠ[𝓝 v] fun _ ↦ 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hv] with r hr
      exact cutoff_of_le_norm hρ g (le_of_lt hr)
    rw [he.fderiv.fderiv_eq]
    rw [norm_fderiv_fderiv, iteratedFDeriv_const_of_ne two_ne_zero, Pi.zero_apply, norm_zero]
    positivity
  have hvmem : v ∈ ball (0 : V) (3 * ρ) := mem_ball_zero_iff.2 (by linarith)
  have hsub : closedBall (0 : V) (2 * ρ) ⊆ ball 0 (3 * ρ) :=
    closedBall_subset_ball (by linarith)
  have hd₁ : ∀ w ∈ closedBall (0 : V) (2 * ρ), ‖fderiv ℝ g w‖ ≤ B * (2 * ρ) := fun w hw ↦ by
    have := (convex_closedBall (0 : V) (2 * ρ)).norm_image_sub_le_of_norm_fderiv_le
      (f := fderiv ℝ g) (fun x hx ↦ ((hg.contDiffAt (isOpen_ball.mem_nhds (hsub hx))).fderiv_right
        (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero) hB
      (mem_closedBall_self (by positivity)) hw
    rw [hg1, sub_zero, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hw) hB0)
  have hd₀ : ‖g v‖ ≤ B * (2 * ρ) * (2 * ρ) := by
    have := (convex_closedBall (0 : V) (2 * ρ)).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx ↦ (hg.contDiffAt (isOpen_ball.mem_nhds (hsub hx))).differentiableAt (by simp))
      hd₁ (mem_closedBall_self (by positivity)) (mem_closedBall_zero_iff.2 hv)
    rw [hg0, sub_zero, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left hv (by positivity))
  set L : V →L[ℝ] V := ρ⁻¹ • ContinuousLinearMap.id ℝ V
  have hL : ‖L‖ ≤ ρ⁻¹ := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ by
    simp [L, norm_smul, abs_of_pos hρ]
  set χ : V → ℝ := fun u ↦ unitCutoff V (L u)
  have hχ' : ContDiff ℝ ∞ χ := hχ.comp L.contDiff
  have hLv : L v ∈ closedBall (0 : V) 2 := by
    rw [mem_closedBall_zero_iff]
    simp [L, norm_smul, abs_of_pos hρ, inv_mul_le_iff₀ hρ]
    linarith
  have hχd : ∀ i ≤ 2, ‖iteratedFDeriv ℝ i χ v‖ ≤ A * ρ⁻¹ ^ i := fun i hi ↦ by
    rw [show χ = unitCutoff V ∘ L from rfl, L.iteratedFDeriv_comp_right hχ v (by exact_mod_cast le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul (hA i hi _ hLv) (pow_le_pow_left₀ (norm_nonneg _) hL i) (by positivity) hA0
  rw [show cutoff ρ g = fun u ↦ χ u • g u from rfl, norm_fderiv_fderiv]
  rw [← iteratedFDerivWithin_of_isOpen 2 isOpen_ball hvmem]
  refine (norm_iteratedFDerivWithin_smul_le hχ'.contDiffOn hg isOpen_ball.uniqueDiffOn hvmem
    (n := 2) (WithTop.coe_le_coe.2 le_top)).trans ?_
  simp only [iteratedFDerivWithin_of_isOpen _ isOpen_ball hvmem, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul,
    Nat.choose_one_right, Nat.cast_ofNat, Nat.choose_self, Nat.sub_zero]
  rw [← norm_fderiv_fderiv g v, norm_iteratedFDeriv_one (f := g), norm_iteratedFDeriv_zero (f := g)]
  have h0 := hχd 0 (Nat.zero_le 2)
  have h1 := hχd 1 one_le_two
  have h2 := hχd 2 le_rfl
  rw [pow_zero, mul_one] at h0
  have e0 := mul_le_mul h0 (hB v (mem_closedBall_zero_iff.2 hv)) (norm_nonneg _) hA0
  have e1 := mul_le_mul h1 (hd₁ v (mem_closedBall_zero_iff.2 hv)) (norm_nonneg _) (by positivity)
  have e2 := mul_le_mul h2 hd₀ (norm_nonneg _) (by positivity)
  have k1 : A * ρ⁻¹ ^ 1 * (B * (2 * ρ)) = 2 * A * B := by field_simp
  have k2 : A * ρ⁻¹ ^ 2 * (B * (2 * ρ) * (2 * ρ)) = 4 * A * B := by field_simp; ring
  rw [k1] at e1
  rw [k2] at e2
  have hAB : 0 ≤ A * B := by positivity
  nlinarith

end TangleGeneral.Higher
