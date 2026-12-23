import Canon.Other.Proofs.Lemmas.Skein.Homotopy.ChartCoord
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Chart windows in which framed points may be pushed inwards

A push window is a small neighbourhood of a point in an extended chart with a direction that
points into the range of the model; all nearby directions, scaled down, push the neighbourhood
into the interior. A periodic bump cuts the push off outside a square of parameters.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I M) in
/-- A centre with a radius and a direction into the model such that every point within the radius
can be pushed along all nearby directions without leaving the chart. -/
structure PushWindow where
  /-- The point whose extended chart is used. -/
  centre : M
  /-- The direction of the push. -/
  direction : E
  /-- The radius. -/
  radius : ℝ
  radius_pos : 0 < radius
  ball_subset : Metric.ball (extChartAt I centre centre + direction) (3 * radius) ⊆ range I
  inter_subset : Metric.ball (extChartAt I centre centre) (‖direction‖ + 3 * radius) ∩ range I ⊆
    (extChartAt I centre).target

namespace PushWindow

/-- The points of a push window. -/
def dom (W : PushWindow I M) : Set M :=
  (extChartAt I W.centre).source ∩
    extChartAt I W.centre ⁻¹' Metric.ball (extChartAt I W.centre W.centre) W.radius

lemma isOpen_dom (W : PushWindow I M) : IsOpen W.dom :=
  (continuousOn_extChartAt W.centre).isOpen_inter_preimage (isOpen_extChartAt_source _)
    Metric.isOpen_ball

lemma centre_mem_dom (W : PushWindow I M) : W.centre ∈ W.dom :=
  ⟨mem_extChartAt_source _, Metric.mem_ball_self W.radius_pos⟩

/-- The vector by which the parameter `θ` pushes. -/
def shift (W : PushWindow I M) (θ : ℝ × E) : E := θ.1 ^ 2 • (W.direction + θ.2)

/-- The parameters that keep a push inside the chart. -/
def params (W : PushWindow I M) : Set (ℝ × E) := Ioo (-1) 1 ×ˢ Metric.ball 0 W.radius

lemma isOpen_params (W : PushWindow I M) : IsOpen W.params := isOpen_Ioo.prod Metric.isOpen_ball

lemma zero_mem_params (W : PushWindow I M) : (0, 0) ∈ W.params :=
  ⟨by norm_num, Metric.mem_ball_self W.radius_pos⟩

lemma shift_zero (W : PushWindow I M) : W.shift (0, 0) = 0 := by simp [shift]

lemma push_mem (W : PushWindow I M) {y : M} (hy : y ∈ W.dom) {θ : ℝ × E} (hθ : θ ∈ W.params)
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    extChartAt I W.centre y + b • W.shift θ ∈ (extChartAt I W.centre).target ∧
      (b • θ.1 ^ 2 ≠ 0 → extChartAt I W.centre y + b • W.shift θ ∈ interior (range I)) := by
  set x := extChartAt I W.centre y
  set μ := b * θ.1 ^ 2
  have hx : x ∈ range I := extChartAt_target_subset_range _
      ((extChartAt I W.centre).map_source hy.1)
  have hxd : ‖x - extChartAt I W.centre W.centre‖ < W.radius := by
    rw [← dist_eq_norm]; exact hy.2
  have hw : ‖θ.2‖ < W.radius := by simpa using hθ.2
  have hq : x + (W.direction + θ.2) ∈ interior (range I) := by
    refine interior_maximal W.ball_subset Metric.isOpen_ball ?_
    rw [Metric.mem_ball, dist_eq_norm,
      show x + (W.direction + θ.2) - (extChartAt I W.centre W.centre + W.direction) =
        (x - extChartAt I W.centre W.centre) + θ.2 by abel]
    linarith [norm_add_le (x - extChartAt I W.centre W.centre) θ.2, W.radius_pos]
  have hμ0 : 0 ≤ μ := mul_nonneg hb0 (sq_nonneg _)
  have hμ1 : μ ≤ 1 := mul_le_one₀ hb1 (sq_nonneg _)
    (by nlinarith [hθ.1.1, hθ.1.2])
  have he : x + b • W.shift θ = (1 - μ) • x + μ • (x + (W.direction + θ.2)) := by
    simp only [shift, μ, smul_smul]; module
  refine ⟨W.inter_subset ⟨?_, he ▸ I.convex_range hx (interior_subset hq) (by linarith) hμ0
    (by ring)⟩, fun hne => he ▸ I.convex_range.combo_self_interior_mem_interior hx hq (by linarith)
    (lt_of_le_of_ne hμ0 (Ne.symm hne)) (by ring)⟩
  rw [Metric.mem_ball, dist_eq_norm,
    show x + b • W.shift θ - extChartAt I W.centre W.centre =
      (x - extChartAt I W.centre W.centre) + μ • (W.direction + θ.2) by
        simp only [shift, μ, smul_smul]; module]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, Real.norm_of_nonneg hμ0]
  nlinarith [norm_add_le W.direction θ.2, norm_nonneg (W.direction + θ.2), W.radius_pos]

end PushWindow

/-- Every point is the centre of a push window. -/
theorem exists_pushWindow (x : M) : ∃ W : PushWindow I M, W.centre = x := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin (I := I) x)
  obtain ⟨z, hz, hzd⟩ := Metric.mem_closure_iff.1
    (I.range_subset_closure_interior (extChartAt_target_subset_range x (mem_extChartAt_target x)))
    (ρ / 2) (by linarith)
  obtain ⟨r, hr, hrball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz)
  refine ⟨⟨x, z - extChartAt I x x, min r (ρ / 2) / 3, by positivity, ?_, ?_⟩, rfl⟩
  · rw [add_sub_cancel, mul_div_cancel₀ _ three_ne_zero]
    exact (Metric.ball_subset_ball (min_le_left _ _)).trans hrball
  · refine (inter_subset_inter_left _ (Metric.ball_subset_ball ?_)).trans hball
    rw [mul_div_cancel₀ _ three_ne_zero, ← dist_eq_norm, dist_comm]
    linarith [min_le_right r (ρ / 2)]

/-- The bump of the line that is one up to `r` and zero from `2 * r` on. -/
def lineBump (r : ℝ) (hr : 0 < r) : ContDiffBump (0 : ℝ) := ⟨r, 2 * r, hr, by linarith⟩

/-- A bump of two parameters, of period one in the second: one on the square of radius `r`
around `(a, b)` and zero outside that of radius `2 * r`, measured by `|s - a|` and
`|sin π (t - b)|`. -/
def squareBump (a b r : ℝ) (hr : 0 < r) (p : ℝ × ℝ) : ℝ :=
  lineBump r hr (p.1 - a) * lineBump r hr (Real.sin (Real.pi * (p.2 - b)))

/-- The square of radius `r` around `(a, b)` and its translates by the period. -/
def periodicSquare (a b r : ℝ) : Set (ℝ × ℝ) :=
  {p | |p.1 - a| ≤ r ∧ |Real.sin (Real.pi * (p.2 - b))| ≤ r}

lemma isClosed_periodicSquare (a b r : ℝ) : IsClosed (periodicSquare a b r) :=
  ((isClosed_le (f := fun p : ℝ × ℝ => |p.1 - a|) (g := fun _ => r) (by fun_prop)
    (by fun_prop)).inter
    (isClosed_le (f := fun p : ℝ × ℝ => |Real.sin (Real.pi * (p.2 - b))|) (g := fun _ => r)
      (by fun_prop) (by fun_prop)))

section squareBump

variable {a b r : ℝ} (hr : 0 < r)

lemma contDiff_squareBump : ContDiff ℝ ∞ (squareBump a b r hr) := by
  unfold squareBump
  exact ((ContDiffBump.contDiff _).comp (by fun_prop)).mul
    ((ContDiffBump.contDiff _).comp (by fun_prop))

lemma squareBump_mem_Icc (p : ℝ × ℝ) : squareBump a b r hr p ∈ Icc (0 : ℝ) 1 := by
  unfold squareBump
  exact ⟨mul_nonneg (ContDiffBump.nonneg _) (ContDiffBump.nonneg _),
    mul_le_one₀ (ContDiffBump.le_one _) (ContDiffBump.nonneg _) (ContDiffBump.le_one _)⟩

lemma squareBump_eq_one {p : ℝ × ℝ} (hp : p ∈ periodicSquare a b r) :
    squareBump a b r hr p = 1 := by
  unfold squareBump
  rw [ContDiffBump.one_of_mem_closedBall _ (by simpa [lineBump] using hp.1),
    ContDiffBump.one_of_mem_closedBall _ (by simpa [lineBump] using hp.2), mul_one]

lemma tsupport_squareBump_subset :
    tsupport (squareBump a b r hr) ⊆ periodicSquare a b (2 * r) := by
  refine closure_minimal (fun p hp => ?_) (isClosed_periodicSquare _ _ _)
  by_contra h
  refine hp ?_
  rw [periodicSquare, mem_ofPred_eq, not_and_or, not_le, not_le] at h
  unfold squareBump
  rcases h with h | h
  · rw [ContDiffBump.zero_of_le_dist _ (by simpa [lineBump] using h.le), zero_mul]
  · rw [mul_comm, ContDiffBump.zero_of_le_dist _ (by simpa [lineBump] using h.le), zero_mul]

lemma periodic_squareBump (s : ℝ) :
    Function.Periodic (fun t => squareBump a b r hr (s, t)) 1 := fun t => by
  simp only [squareBump]
  rw [show Real.pi * (t + 1 - b) = Real.pi * (t - b) + Real.pi by ring, Real.sin_add_pi,
    ContDiffBump.neg]

end squareBump

/-- A point of a small periodic square is, up to the period, close to its centre. -/
lemma exists_int_dist_le {a b r : ℝ} {p : ℝ × ℝ} (hp : p ∈ periodicSquare a b r) :
    ∃ k : ℤ, dist (p.1, p.2 - k) (a, b) ≤ r := by
  refine ⟨round (p.2 - b), ?_⟩
  set u := p.2 - b - round (p.2 - b)
  have hsin : |Real.sin (Real.pi * u)| = |Real.sin (Real.pi * (p.2 - b))| := by
    rw [show Real.pi * u = Real.pi * (p.2 - b) - round (p.2 - b) * Real.pi by ring,
      Real.sin_sub_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul]
  have hu := abs_sub_round (p.2 - b)
  have hle : 2 * |u| ≤ |Real.sin (Real.pi * u)| := by
    have hJ := Real.mul_abs_le_abs_sin (x := Real.pi * u)
      (by rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos])
    rw [abs_mul, abs_of_pos Real.pi_pos] at hJ
    field_simp at hJ
    linarith
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
  refine ⟨hp.1, ?_⟩
  rw [show p.2 - (round (p.2 - b) : ℝ) - b = u by simp only [u]; ring]
  linarith [abs_nonneg u, hp.2]

end Canon.Skein
