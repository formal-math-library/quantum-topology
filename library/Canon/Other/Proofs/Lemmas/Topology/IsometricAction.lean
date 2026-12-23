import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# Properly discontinuous isometric actions

An isometric action is properly discontinuous as soon as, at each point, only finitely many
elements move that point by less than some positive amount.

## Main results

* `Canon.properlyDiscontinuousSMul_of_finite_dist_lt`
-/

open Set Metric

namespace Canon

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]

/-- If few elements move a point a little, few move it close to any given point. -/
theorem finite_dist_smul_lt {x : X} {r : ℝ} (hx : {g : G | dist (g • x) x < r}.Finite) (y : X) :
    {g : G | dist (g • x) y < r / 2}.Finite := by
  rcases eq_empty_or_nonempty {g : G | dist (g • x) y < r / 2} with he | ⟨a, ha⟩
  · rw [he]
    exact finite_empty
  refine (hx.image (a * ·)).subset fun g hg => ⟨a⁻¹ * g, ?_, mul_inv_cancel_left a g⟩
  show dist ((a⁻¹ * g) • x) x < r
  rw [mul_smul, ← dist_smul a, smul_inv_smul]
  have h₁ : dist (g • x) y < r / 2 := hg
  have h₂ : dist (a • x) y < r / 2 := ha
  linarith [dist_triangle_right (g • x) (a • x) y]

/-- An isometric action is properly discontinuous when only finitely many elements move each
point a little. -/
theorem properlyDiscontinuousSMul_of_finite_dist_lt
    (h : ∀ x : X, ∃ r > 0, {g : G | dist (g • x) x < r}.Finite) :
    ProperlyDiscontinuousSMul G X := by
  refine ⟨fun {K L} hK hL => ?_⟩
  choose r hr hfin using h
  obtain ⟨t, -, ht⟩ := (hK.prod hL).elim_nhds_subcover
    (fun z : X × X => ball z.1 (r z.1 / 4) ×ˢ ball z.2 (r z.1 / 4))
    (fun z _ => prod_mem_nhds (ball_mem_nhds _ (by linarith [hr z.1]))
      (ball_mem_nhds _ (by linarith [hr z.1])))
  refine (t.finite_toSet.biUnion fun z _ => finite_dist_smul_lt (hfin z.1) z.2).subset
    fun g hg => ?_
  obtain ⟨_, ⟨a, ha, rfl⟩, hga⟩ := hg
  obtain ⟨z, hz, hza, hzb⟩ := mem_iUnion₂.1 (ht (show (a, g • a) ∈ K ×ˢ L from ⟨ha, hga⟩))
  refine mem_biUnion hz (show dist (g • z.1) z.2 < r z.1 / 2 from ?_)
  have h₁ : dist (g • z.1) (g • a) < r z.1 / 4 := by
    rw [dist_smul, dist_comm]
    exact hza
  linarith [dist_triangle (g • z.1) (g • a) z.2, mem_ball.1 hzb]

end Canon
