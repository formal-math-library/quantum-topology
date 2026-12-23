/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The roots of a function of two variables over a small disc

A function of `(x, y)` near the origin of `ℂ × ℂ` that differs in higher order from a form of
degree `n` not vanishing at `(0, 1)` has, over each small `x ≠ 0`, a zero with `‖y‖ ≤ C ‖x‖`, and
all its small zeros other than the origin lie strictly inside this cone.

## Main declarations

* `SkeinStructure.PlaneCurve.RootDisc`: the cone over a small disc that holds the zeros.
* `SkeinStructure.PlaneCurve.exists_rootDisc`: it exists.
-/

open Metric
open scoped ContDiff

noncomputable section

namespace SkeinStructure.PlaneCurve

/-- A cone `‖y‖ ≤ C ‖x‖` over the disc `‖x‖ < δ` that holds the zeros of `G` near the origin,
with at least one zero over each point, all of them simple in `y`. -/
structure RootDisc (G : ℂ × ℂ → ℂ) where
  /-- The opening of the cone. -/
  C : ℝ
  /-- The radius of the disc. -/
  δ : ℝ
  one_le : 1 ≤ C
  δ_pos : 0 < δ
  contDiffOn : ContDiffOn ℂ ∞ G (ball 0 (C * δ))
  regular : ∀ p : ℂ × ℂ, p ≠ 0 → ‖p‖ < C * δ → G p = 0 → fderiv ℂ G p (0, 1) ≠ 0
  cone : ∀ p : ℂ × ℂ, p ≠ 0 → ‖p‖ < C * δ → G p = 0 → ‖p.2‖ < C * ‖p.1‖
  exists_root : ∀ x : ℂ, x ≠ 0 → ‖x‖ < δ → ∃ y : ℂ, ‖y‖ ≤ C * ‖x‖ ∧ G (x, y) = 0

/-- A form of degree `n` that does not vanish at `(0, 1)` is at least a multiple of `‖b‖ ^ n`
in a cone about the axis `a = 0`. -/
theorem exists_cone_bound {φ : ℂ × ℂ → ℂ} {n : ℕ} (hφ : Continuous φ)
    (hhom : ∀ c a b : ℂ, φ (c * a, c * b) = c ^ n * φ (a, b)) (hv : φ (0, 1) ≠ 0) :
    ∃ η c : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < c ∧
      ∀ a b : ℂ, b ≠ 0 → ‖a‖ ≤ η * ‖b‖ → c * ‖b‖ ^ n ≤ ‖φ (a, b)‖ := by
  have hc : 0 < ‖φ (0, 1)‖ / 2 := by positivity
  have h : ∀ᶠ a in nhds (0 : ℂ), ‖φ (0, 1)‖ / 2 ≤ ‖φ (a, 1)‖ := by
    have hcont : ContinuousAt (fun a : ℂ => ‖φ (a, 1)‖) 0 := by fun_prop
    exact (hcont.eventually (eventually_gt_nhds (half_lt_self (norm_pos_iff.2 hv)))).mono
      fun _ h => h.le
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨min (η / 2) 1, ‖φ (0, 1)‖ / 2, by positivity, min_le_right _ _, hc, fun a b hb hab => ?_⟩
  have hlt : ‖a / b‖ < η := by
    rw [norm_div, div_lt_iff₀ (norm_pos_iff.2 hb)]
    refine hab.trans_lt (mul_lt_mul_of_pos_right ?_ (norm_pos_iff.2 hb))
    exact (min_le_left _ _).trans_lt (half_lt_self hη)
  rw [show φ (a, b) = b ^ n * φ (a / b, 1) by
    rw [← hhom, mul_div_cancel₀ _ hb, mul_one], norm_mul, norm_pow, mul_comm]
  exact mul_le_mul_of_nonneg_left (hball (by simpa [dist_eq_norm] using hlt)) (by positivity)

/-- The polynomial `φ (1, t)` in the slope `t` has a root. -/
theorem exists_slope_root {φ : ℂ × ℂ → ℂ} {n : ℕ} (hn : 0 < n) (hφ : Continuous φ)
    (hhom : ∀ c a b : ℂ, φ (c * a, c * b) = c ^ n * φ (a, b)) (hv : φ (0, 1) ≠ 0)
    {Q : Polynomial ℂ} (hQ : ∀ t : ℂ, Q.eval t = φ (1, t)) : ∃ a : ℂ, φ (1, a) = 0 := by
  by_contra hne
  have hconst : Q = Polynomial.C (Q.coeff 0) := by
    refine Polynomial.eq_C_of_degree_le_zero (not_lt.1 fun hd => ?_)
    obtain ⟨a, ha⟩ := Complex.exists_root hd
    exact hne ⟨a, by rw [← hQ]; exact ha⟩
  have heq : ∀ a : ℂ, φ (a, 1) = a ^ n * Q.coeff 0 := by
    have hoff : Set.EqOn (fun a : ℂ => φ (a, 1)) (fun a => a ^ n * Q.coeff 0) {0}ᶜ := by
      intro a ha
      show φ (a, 1) = _
      rw [show φ (a, 1) = φ (a * 1, a * a⁻¹) by rw [mul_one, mul_inv_cancel₀ ha], hhom, ← hQ,
        hconst, Polynomial.eval_C, Polynomial.coeff_C_zero]
    exact fun a => congrFun
      (Continuous.ext_on (dense_compl_singleton 0) (by fun_prop) (by fun_prop) hoff) a
  exact hv (by rw [heq 0, zero_pow hn.ne', zero_mul])

/-- **The cone and the disc exist.** -/
theorem exists_rootDisc {G φ : ℂ × ℂ → ℂ} {ρ K : ℝ} {n : ℕ} {Q : Polynomial ℂ} (hρ : 0 < ρ)
    (hG : ContDiffOn ℂ ∞ G (ball 0 ρ)) (hn : 0 < n) (hφ : Continuous φ)
    (hhom : ∀ c a b : ℂ, φ (c * a, c * b) = c ^ n * φ (a, b)) (hv : φ (0, 1) ≠ 0)
    (hQ : ∀ t : ℂ, Q.eval t = φ (1, t))
    (hbound : ∀ p : ℂ × ℂ, ‖p‖ < ρ → ‖G p - φ p‖ ≤ K * ‖p‖ ^ (n + 1))
    (hreg : ∀ p : ℂ × ℂ, p ≠ 0 → ‖p‖ < ρ → G p = 0 → fderiv ℂ G p (0, 1) ≠ 0) :
    Nonempty (RootDisc G) := by
  obtain ⟨η, c, hη, hη1, hc, hcone⟩ := exists_cone_bound hφ hhom hv
  obtain ⟨a₁, ha₁⟩ := exists_slope_root hn hφ hhom hv hQ
  obtain ⟨C, hηC, haC⟩ : ∃ C : ℝ, η⁻¹ ≤ C ∧ ‖a₁‖ + 1 ≤ C :=
    ⟨max η⁻¹ (‖a₁‖ + 1), le_max_left _ _, le_max_right _ _⟩
  have hC1 : 1 ≤ C := (one_le_inv₀ hη |>.2 hη1).trans hηC
  have hC : 0 < C := by linarith
  set M := max K 0 + 1 with hMdef
  have hM : 0 < M := by positivity
  have hKM : K ≤ M := (le_max_left K 0).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨r₀, hr₀, hr₀ρ, hr₀c⟩ : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ ρ ∧ r₀ * (2 * M) ≤ c :=
    ⟨min ρ (c / (2 * M)), lt_min hρ (by positivity), min_le_left _ _,
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)⟩
  have hup : ∀ p : ℂ × ℂ, ‖p‖ < r₀ → ‖G p - φ p‖ ≤ M * ‖p‖ ^ (n + 1) := fun p hp =>
    (hbound p (hp.trans_le hr₀ρ)).trans (mul_le_mul_of_nonneg_right hKM (by positivity))
  have hlow : ∀ a b : ℂ, b ≠ 0 → ‖a‖ ≤ η * ‖b‖ → ‖b‖ < r₀ → c / 2 * ‖b‖ ^ n ≤ ‖G (a, b)‖ := by
    intro a b hb hab hr
    have hnorm : ‖(a, b)‖ = ‖b‖ :=
      max_eq_right (hab.trans (mul_le_of_le_one_left (norm_nonneg _) hη1))
    have h1 := hcone a b hb hab
    have h2 := hup (a, b) (by rwa [hnorm])
    rw [hnorm] at h2
    have h3 : ‖φ (a, b)‖ ≤ ‖G (a, b)‖ + ‖G (a, b) - φ (a, b)‖ := by
      rw [norm_sub_rev]
      exact norm_le_norm_add_norm_sub' _ _
    have h4 : M * ‖b‖ ^ (n + 1) ≤ c / 2 * ‖b‖ ^ n := by
      rw [pow_succ, ← mul_assoc, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    linarith
  have hzero : ∀ p : ℂ × ℂ, p ≠ 0 → ‖p‖ < r₀ → G p = 0 → ‖p.2‖ < C * ‖p.1‖ := by
    rintro ⟨a, b⟩ hp hr hG0
    by_contra hle
    rw [not_lt] at hle
    have hab : ‖a‖ ≤ η * ‖b‖ := by
      have : η⁻¹ * ‖a‖ ≤ ‖b‖ := (mul_le_mul_of_nonneg_right hηC (norm_nonneg _)).trans hle
      rwa [inv_mul_le_iff₀ hη] at this
    have hb : b ≠ 0 := by
      rintro rfl
      exact hp (Prod.ext (norm_le_zero_iff.1 (by simpa using hab)) rfl)
    have h := hlow a b hb hab ((norm_snd_le (a, b)).trans_lt hr)
    rw [hG0, norm_zero] at h
    nlinarith [pow_pos (norm_pos_iff.2 hb) n]
  refine ⟨⟨C, r₀ / C, hC1, by positivity, hG.mono (ball_subset_ball ?_),
    fun p h0 hp => hreg p h0 ?_,
    fun p h0 hp => hzero p h0 ?_, ?_⟩⟩
  · rw [mul_div_cancel₀ _ hC.ne']; exact hr₀ρ
  · rw [mul_div_cancel₀ _ hC.ne'] at hp; exact hp.trans_le hr₀ρ
  · rwa [mul_div_cancel₀ _ hC.ne'] at hp
  intro x hx hxδ
  by_contra hne
  set r := C * ‖x‖ with hrdef
  have hr : 0 < r := by positivity
  have hr' : r < r₀ := by rwa [lt_div_iff₀ hC, mul_comm] at hxδ
  have hG0 : ∀ z ∈ closedBall (0 : ℂ) r, G (x, z) ≠ 0 := fun z hz h =>
    hne ⟨z, mem_closedBall_zero_iff.1 hz, h⟩
  have hmaps : ∀ z ∈ closedBall (0 : ℂ) r, ((x, z) : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) ρ := fun z hz => by
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
    exact ⟨((le_mul_of_one_le_left (norm_nonneg x) hC1).trans_lt hr').trans_le hr₀ρ,
      ((mem_closedBall_zero_iff.1 hz).trans_lt hr').trans_le hr₀ρ⟩
  have hinv : DiffContOnCl ℂ (fun z : ℂ => (G (x, z))⁻¹) (ball 0 r) :=
    DifferentiableOn.diffContOnCl fun z hz => by
      rw [closure_ball _ hr.ne'] at hz
      exact (((hG.contDiffAt (isOpen_ball.mem_nhds (hmaps z hz))).differentiableAt (by simp)).comp z
        ((differentiableAt_const x).prodMk differentiableAt_id)).inv (hG0 z hz)
        |>.differentiableWithinAt
  have hmem : a₁ * x ∈ closedBall (0 : ℂ) r := by
    rw [mem_closedBall_zero_iff, norm_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le (C := (c / 2 * r ^ n)⁻¹)
    isBounded_ball hinv ?_ (z := a₁ * x) (by rwa [closure_ball _ hr.ne'])
  · rw [norm_inv, inv_le_inv₀ (norm_pos_iff.2 (hG0 _ hmem)) (by positivity)] at hmax
    have hφ0 : φ (x, a₁ * x) = 0 := by
      rw [show ((x, a₁ * x) : ℂ × ℂ) = (x * 1, x * a₁) by rw [mul_one, mul_comm], hhom, ha₁,
        mul_zero]
    have hnorm : ‖(x, a₁ * x)‖ ≤ r :=
      max_le (le_mul_of_one_le_left (norm_nonneg x) hC1) (mem_closedBall_zero_iff.1 hmem)
    have hpos : 0 < ‖(x, a₁ * x)‖ := (norm_pos_iff.2 hx).trans_le (norm_fst_le (x, a₁ * x))
    have h2 := hup (x, a₁ * x) (hnorm.trans_lt hr')
    rw [hφ0, sub_zero] at h2
    have h3 : M * ‖(x, a₁ * x)‖ ^ (n + 1) ≤ M * r ^ (n + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le hnorm _) hM.le
    have h4 : c / 2 * r ^ n ≤ M * r ^ (n + 1) := hmax.trans (h2.trans h3)
    rw [pow_succ] at h4
    have h5 : M * r < c / 2 := by nlinarith
    have h6 := mul_lt_mul_of_pos_right h5 (pow_pos hr n)
    linarith
  · intro z hz
    rw [frontier_ball _ hr.ne', mem_sphere_zero_iff_norm] at hz
    rw [norm_inv]
    refine inv_anti₀ (by positivity) ?_
    have hz0 : z ≠ 0 := norm_pos_iff.1 (hz.symm ▸ hr)
    have hxz : ‖x‖ ≤ η * ‖z‖ := by
      rw [hz, hrdef, ← mul_assoc]
      exact le_mul_of_one_le_left (norm_nonneg _)
        ((inv_le_iff_one_le_mul₀' hη).1 hηC)
    simpa [hz] using hlow x z hz0 hxz (hz.symm ▸ hr')

end SkeinStructure.PlaneCurve
