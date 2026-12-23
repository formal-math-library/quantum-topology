/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.PlaneLoop
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Puiseux root systems

The roots over a small punctured disc of a function of `(x, y)` are finitely many analytic
functions of `T` with `x = T ^ N`, which a turn `T ↦ exp (2πi/N) T` permutes and which differ from
one another at small `T ≠ 0`.  Over the circle `‖x‖ = r ^ N` they form a loop of points, whose
braid does not depend on `r`.

## Main definitions

* `SkeinStructure.PlaneCurve.RootSystem n`: `n` such functions.
* `SkeinStructure.PlaneCurve.RootSystem.HasBraid S β`: the braid of its small loops.
* `SkeinStructure.PlaneCurve.RootSystem.Parametrizes S G`: its points are the zeros of `G`.

## Main results

* `SkeinStructure.PlaneCurve.RootSystem.exists_isRadius`: a disc on which all its laws hold.
* `SkeinStructure.PlaneCurve.RootSystem.planeHomotopic_loop`: small loops are homotopic.
* `SkeinStructure.PlaneCurve.RootSystem.exists_hasBraid`: the braid exists.
-/

open scoped ContDiff Topology
open Filter Metric

noncomputable section

namespace SkeinStructure.PlaneCurve

open Braid

/-- Finitely many analytic functions of `T`, the roots over `x = T ^ N`. -/
structure RootSystem (n : ℕ) where
  N : ℕ
  N_pos : 0 < N
  root : Fin n → ℂ → ℂ
  perm : Equiv.Perm (Fin n)
  analyticAt : ∀ i, AnalyticAt ℂ (root i) 0
  shift : ∀ i, ∀ᶠ T in 𝓝 0,
    root i (Complex.exp (2 * Real.pi / N * Complex.I) * T) = root (perm i) T
  distinct : ∀ i j, i ≠ j → ∀ᶠ T in 𝓝[≠] 0, root i T ≠ root j T

namespace RootSystem

variable {n : ℕ} (S : RootSystem n)

/-- All roots start at the origin. -/
def IsCentred : Prop := ∀ i, S.root i 0 = 0

/-- The laws of the system hold on the disc of radius `δ`. -/
structure IsRadius (δ : ℝ) : Prop where
  pos : 0 < δ
  analyticOnNhd : ∀ i, AnalyticOnNhd ℂ (S.root i) (ball 0 δ)
  shift : ∀ i, ∀ T ∈ ball (0 : ℂ) δ,
    S.root i (Complex.exp (2 * Real.pi / S.N * Complex.I) * T) = S.root (S.perm i) T
  injective : ∀ T ∈ ball (0 : ℂ) δ, T ≠ 0 → ∀ i j, S.root i T = S.root j T → i = j

/-- A root system has a radius. -/
theorem exists_isRadius : ∃ δ, S.IsRadius δ := by
  have h : ∀ᶠ T in 𝓝 (0 : ℂ), (∀ i, AnalyticAt ℂ (S.root i) T) ∧
      (∀ i, S.root i (Complex.exp (2 * Real.pi / S.N * Complex.I) * T) = S.root (S.perm i) T) ∧
      (T ≠ 0 → ∀ i j, S.root i T = S.root j T → i = j) := by
    refine ((eventually_all.2 fun i => (S.analyticAt i).eventually_analyticAt).and
      ((eventually_all.2 S.shift).and ?_))
    have h : ∀ᶠ T in 𝓝[≠] (0 : ℂ), ∀ i j, S.root i T = S.root j T → i = j := by
      refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ _ => hij
      · exact (S.distinct i j hij).mono fun _ h e => absurd e h
    simpa [eventually_nhdsWithin_iff] using h
  obtain ⟨δ, hδ, hball⟩ := eventually_nhds_iff_ball.1 h
  exact ⟨δ, hδ, fun i T hT => (hball T hT).1 i, fun i T hT => (hball T hT).2.1 i,
    fun T hT => (hball T hT).2.2⟩

/-- A smaller radius is a radius as well. -/
theorem IsRadius.mono {δ δ' : ℝ} (h : S.IsRadius δ) (hpos : 0 < δ') (hle : δ' ≤ δ) :
    S.IsRadius δ' :=
  ⟨hpos, fun i => (h.analyticOnNhd i).mono (ball_subset_ball hle),
    fun i T hT => h.shift i T (ball_subset_ball hle hT),
    fun T hT => h.injective T (ball_subset_ball hle hT)⟩

/-- The parameter over the angle `θ` of `x`. -/
def param (r θ : ℝ) : ℂ := (r : ℂ) * Complex.exp (θ / S.N * Complex.I)

/-- The roots over the circle `‖x‖ = r ^ N`. -/
def loop (r : ℝ) : Fin n → ℝ → ℂ := fun i θ => S.root i (S.param r θ)

/-- The parameter of radius `r` has absolute value `|r|`. -/
theorem norm_param (r θ : ℝ) : ‖S.param r θ‖ = |r| := by
  simp [param, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.norm_exp_ofReal_mul_I]

/-- The power `N` of the parameter in polar form. -/
theorem param_pow (r θ : ℝ) :
    S.param r θ ^ S.N = (r : ℂ) ^ S.N * Complex.exp (θ * Complex.I) := by
  have hN : (S.N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 S.N_pos.ne'
  rw [param, mul_pow, ← Complex.exp_nat_mul, ← mul_assoc, mul_div_cancel₀ _ hN]

/-- A full turn multiplies the parameter by the root of unity. -/
theorem param_add_two_pi (r θ : ℝ) : S.param r (θ + 2 * Real.pi) =
    Complex.exp (2 * Real.pi / S.N * Complex.I) * S.param r θ := by
  simp only [param, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [mul_left_comm, ← Complex.exp_add, ← add_mul]
  ring_nf

/-- The parameter is smooth in radius and angle. -/
theorem contDiff_param : ContDiff ℝ ∞ fun p : ℝ × ℝ => S.param p.1 p.2 :=
  (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
    ((((Complex.ofRealCLM.contDiff.comp contDiff_snd).div_const _).mul contDiff_const).cexp)

/-- The loops of the roots are smooth in time and angle. -/
theorem contDiff_loop {δ : ℝ} (h : S.IsRadius δ) (i : Fin n) {c : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ c) (hcδ : ∀ u, |c u| < δ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => S.loop (c p.1) i p.2 := by
  have hp : ContDiff ℝ ∞ fun p : ℝ × ℝ => S.param (c p.1) p.2 :=
    S.contDiff_param.comp ((hc.comp contDiff_fst).prodMk contDiff_snd)
  exact contDiff_iff_contDiffAt.2 fun p =>
    ((h.analyticOnNhd i _ (mem_ball_zero_iff.2 (by rw [norm_param]; exact hcδ p.1))).contDiffAt
      (n := ∞).restrict_scalars ℝ).comp p hp.contDiffAt

/-- The roots over a small circle form a loop of the permutation. -/
theorem isPlaneLoop_loop {δ r : ℝ} (h : S.IsRadius δ) (hr : 0 < r) (hrδ : r < δ) :
    IsPlaneLoop S.perm (S.loop r) where
  contDiff i := (S.contDiff_loop h i (contDiff_const (c := r))
    (fun _ => by rwa [abs_of_pos hr])).comp (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id)
  injective θ i j e := by
    refine h.injective _ (mem_ball_zero_iff.2 ?_) ?_ i j e
    · rwa [norm_param, abs_of_pos hr]
    · rw [← norm_ne_zero_iff, norm_param, abs_of_pos hr]
      exact hr.ne'
  shift i θ := by
    simp only [loop, param_add_two_pi]
    exact h.shift i _ (mem_ball_zero_iff.2 (by rwa [norm_param, abs_of_pos hr]))

/-- Small loops are homotopic. -/
theorem planeHomotopic_loop {δ r r' : ℝ} (h : S.IsRadius δ) (hr : 0 < r) (hrδ : r < δ)
    (hr' : 0 < r') (hr'δ : r' < δ) : PlaneHomotopic S.perm (S.loop r) (S.loop r') := by
  set c : ℝ → ℝ := fun u => r + Real.smoothTransition u * (r' - r) with hc
  have hmem : ∀ u, 0 < c u ∧ c u < δ := fun u => by
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    rcases le_total r r' with hle | hle
    · exact ⟨by simp only [hc]; nlinarith [mul_nonneg h0 (sub_nonneg.2 hle)],
        by simp only [hc]; nlinarith [mul_le_of_le_one_left (sub_nonneg.2 hle) h1]⟩
    · exact ⟨by simp only [hc]; nlinarith [mul_le_of_le_one_left (sub_nonneg.2 hle) h1],
        by simp only [hc]; nlinarith [mul_nonneg h0 (sub_nonneg.2 hle)]⟩
  refine ⟨fun u => S.loop (c u), fun i => S.contDiff_loop h i ?_ fun u => ?_,
    fun u _ => S.isPlaneLoop_loop h (hmem u).1 (hmem u).2, ?_, ?_⟩
  · exact contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  · rw [abs_of_pos (hmem u).1]
    exact (hmem u).2
  · simp [hc]
  · simp [hc, Real.smoothTransition.one_of_one_le le_rfl]

/-- The small loops of the system have the braid `β`. -/
def HasBraid (β : BraidGroup n) : Prop :=
  ∀ᶠ r in 𝓝[>] (0 : ℝ), HasPlaneBraid S.perm (S.loop r) β

/-- Every system has a braid. -/
theorem exists_hasBraid : ∃ β, S.HasBraid β := by
  obtain ⟨δ, h⟩ := S.exists_isRadius
  obtain ⟨β, hβ⟩ := (S.isPlaneLoop_loop h (half_pos h.pos)
    (half_lt_self h.pos)).exists_hasPlaneBraid
  refine ⟨β, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT h.pos] with r hr
  exact hβ.of_homotopic
    (S.planeHomotopic_loop h (half_pos h.pos) (half_lt_self h.pos) hr.1 hr.2)

/-- The braid is unique up to conjugacy. -/
theorem HasBraid.isConj {β β' : BraidGroup n} (h : S.HasBraid β) (h' : S.HasBraid β') :
    IsConj β β' :=
  let ⟨_, hr, hr'⟩ := (Eventually.and h h').exists
  hr.isConj hr'

/-- Near the origin the zeros of `G` are the points `(T ^ N, root i T)`. -/
def Parametrizes (G : ℂ × ℂ → ℂ) : Prop :=
  ∃ δ, S.IsRadius δ ∧ ∀ᶠ p in 𝓝 (0 : ℂ × ℂ),
    G p = 0 ↔ ∃ i, ∃ T ∈ ball (0 : ℂ) δ, p = (T ^ S.N, S.root i T)

end RootSystem

end SkeinStructure.PlaneCurve
