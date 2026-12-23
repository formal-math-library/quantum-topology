import Canon.Riemannian.Ball
import Canon.Lemmas.Riemannian.Ball
import Canon.Lemmas.Riemannian.GeodesicDistance
import Canon.Riemannian.Witnesses

/-!
# Tests for the balls of a Riemannian metric

For the flat metric of an inner product space the balls are the balls of the norm, open and
without their boundary sphere; four times the flat metric halves them. The balls are open, contain
their centre for positive radius, are empty otherwise, are symmetric and satisfy the triangle
inequality; a point is in a ball exactly when a path of smaller length joins it to the centre,
and in a discrete space a ball is its centre.
-/

namespace Riemannian.BallSanity

open scoped Manifold ContDiff ENNReal
open Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))

/-- The balls of the flat metric are the open balls of the norm. -/
theorem ball_flat {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (x : F) (r : ℝ) :
    Riemannian.ball (flatMetric F) x r = Metric.ball x r := by
  ext y
  change Manifold.riemannianEDist 𝓘(ℝ, F) x y < _ ↔ _
  rw [show Manifold.riemannianEDist 𝓘(ℝ, F) x y = edist x y from riemannianEDist_flatMetric x y,
    edist_dist, Metric.mem_ball, dist_comm y]
  exact ENNReal.ofReal_lt_ofReal_iff'.trans
    ⟨fun h => h.1, fun h => ⟨h, dist_nonneg.trans_lt h⟩⟩

/-- On the line the unit ball about `0` contains `3/4` and not the boundary point `1`. -/
theorem ball_line :
    (3 / 4 : ℝ) ∈ Riemannian.ball (flatMetric ℝ) (0 : ℝ) 1 ∧
      (1 : ℝ) ∉ Riemannian.ball (flatMetric ℝ) (0 : ℝ) 1 := by
  simp only [ball_flat, Metric.mem_ball, Real.dist_eq]
  norm_num

/-- With four times the flat metric lengths double, so the balls have half the radius. -/
theorem ball_four_flat {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, F) ∞ F (fun x : F => TangentSpace 𝓘(ℝ, F) x))
    (hg : ∀ x v, g.inner x v v = 4 * (flatMetric F).inner x v v) (x : F) (r : ℝ) :
    Riemannian.ball g x r = Metric.ball x (r / 2) := by
  have := ball_eq_ball_of_inner_eq (flatMetric F) g (c := 2) two_pos
    (fun x v => by rw [hg x v]; norm_num) x (r / 2)
  rwa [show 2 * (r / 2) = r by ring, ball_flat] at this

/-- On a Riemannian manifold in the sense of Mathlib, with the metric space distance of `g`, the
balls are the balls of that distance. -/
theorem ball_eq_eball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*}
    [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))
    (h : letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      IsRiemannianManifold 𝓘(ℝ, E) M) (x : M) (r : ℝ) :
    Riemannian.ball g x r = Metric.eball x (ENNReal.ofReal r) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have : IsRiemannianManifold 𝓘(ℝ, E) M := h
  ext y
  simp only [Riemannian.ball, Set.mem_ofPred_eq, Metric.mem_eball]
  rw [edist_comm, IsRiemannianManifold.out (I := 𝓘(ℝ, E)) x y]

/-- The centre lies in every ball of positive radius. -/
theorem self_mem (x : M) {r : ℝ} (hr : 0 < r) : x ∈ Riemannian.ball g x r := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  change Manifold.riemannianEDist 𝓘(ℝ, E) x x < _
  rw [Manifold.riemannianEDist_self]
  exact ENNReal.ofReal_pos.2 hr

/-- A ball of radius at most zero is empty. -/
theorem eq_empty_of_nonpos (x : M) {r : ℝ} (hr : r ≤ 0) : Riemannian.ball g x r = ∅ :=
  Set.eq_empty_of_forall_notMem fun y hy => by
    simp only [Riemannian.ball, Set.mem_ofPred_eq, ENNReal.ofReal_of_nonpos hr] at hy
    exact not_lt_zero hy

/-- `y` is in the ball about `x` exactly when `x` is in the ball about `y`. -/
theorem mem_comm (x y : M) (r : ℝ) :
    y ∈ Riemannian.ball g x r ↔ x ∈ Riemannian.ball g y r := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  simp only [Riemannian.ball, Set.mem_ofPred_eq]
  rw [Manifold.riemannianEDist_comm]

/-- The triangle inequality. -/
theorem mem_add {x y z : M} {r s : ℝ} (hy : y ∈ Riemannian.ball g x r)
    (hz : z ∈ Riemannian.ball g y s) : z ∈ Riemannian.ball g x (r + s) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hr : 0 < r := not_le.1 fun h => (eq_empty_of_nonpos g x h ▸ hy : y ∈ (∅ : Set M))
  have hs : 0 < s := not_le.1 fun h => (eq_empty_of_nonpos g y h ▸ hz : z ∈ (∅ : Set M))
  simp only [Riemannian.ball, Set.mem_ofPred_eq] at hy hz ⊢
  rw [ENNReal.ofReal_add hr.le hs.le]
  exact Manifold.riemannianEDist_triangle.trans_lt (ENNReal.add_lt_add hy hz)

/-- On a regular manifold the balls are open. -/
theorem isOpen_ball [RegularSpace M] (x : M) (r : ℝ) : IsOpen (Riemannian.ball g x r) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x) :=
    isContinuousRiemannianBundle g
  let _ : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) M
  have h : Riemannian.ball g x r = Metric.eball x (ENNReal.ofReal r) := by
    ext y
    exact Iff.of_eq (congrArg (· < ENNReal.ofReal r) (Manifold.riemannianEDist_comm (x := x)))
  rw [h]
  exact Metric.isOpen_eball

/-- A point is in the ball exactly when a `C¹` path of length less than the radius joins it to
the centre. -/
theorem mem_iff_exists_path (x y : M) (r : ℝ) :
    y ∈ Riemannian.ball g x r ↔
      (letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ∃ γ : ℝ → M, γ 0 = x ∧ γ 1 = y ∧
        ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Set.Icc 0 1) ∧
        Manifold.pathELength 𝓘(ℝ, E) γ 0 1 < ENNReal.ofReal r) :=
  letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  ⟨Manifold.exists_lt_of_riemannianEDist_lt, fun ⟨_, h0, h1, hc, hl⟩ =>
    (Manifold.riemannianEDist_le_pathELength hc h0 h1 zero_le_one).trans_lt hl⟩

attribute [local instance] ChartedSpace.ofDiscreteTopology in
/-- In a discrete space, a manifold of dimension zero, a ball of positive radius is its centre:
other components are infinitely far away. -/
theorem ball_discrete (x : Fin 3) {r : ℝ} (hr : 0 < r) :
    haveI : IsManifold (𝓡 0) ∞ (Fin 3) := IsManifold.of_discreteTopology _
    Riemannian.ball (Pinched.zeroMetric (Fin 3)) x r = {x} := by
  have : IsManifold (𝓡 0) ∞ (Fin 3) := IsManifold.of_discreteTopology _
  refine Set.Subset.antisymm (fun y hy => ?_) (Set.singleton_subset_iff.2 (self_mem _ x hr))
  obtain ⟨γ, h0, h1, hc, -⟩ := (mem_iff_exists_path _ x y r).1 hy
  have := isPreconnected_Icc.constant hc.continuousOn (Set.left_mem_Icc.2 zero_le_one)
    (Set.right_mem_Icc.2 (zero_le_one' ℝ))
  simpa [h0, h1] using this.symm

end Riemannian.BallSanity
