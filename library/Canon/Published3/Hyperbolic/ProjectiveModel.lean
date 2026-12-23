/-
The projective model of hyperbolic space.
-/
import Canon.Lemmas.Links3.Hyperbolic.StraightSimplex
import Canon.Published3.Hyperbolic.RayPoint

/-!
# The projective model of hyperbolic space

The points of the open unit ball of `ℝⁿ`, placed in the hyperplane `X₀ = 1` of Minkowski space
`ℝⁿ⁺¹`, are the future vectors with time coordinate one. Each point of hyperbolic space is on the
ray of one of them. The ball is the projective model of hyperbolic space, also called the Klein
model.

## Main definition

* `Published3.Hyperbolic.projectiveModel n`: the homeomorphism from the hyperboloid to the ball.
-/

noncomputable section

open Hyperboloid

namespace Published3.Hyperbolic

variable {n : ℕ}

/-- The vectors of the ball in the hyperplane `X₀ = 1` lie in the future cone. -/
theorem cons_one_mem_futureCone (y : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Fin.cons 1 (y : EuclideanSpace ℝ (Fin n)) ∈ futureCone n :=
  mem_futureCone_iff_norm_lt.2 (mem_ball_zero_iff.1 y.2)

/-- The **projective model** of hyperbolic space, or Klein model: the central projection of the
sheet `Hⁿ` of the hyperboloid to the hyperplane `X₀ = 1`, as a homeomorphism onto the open unit ball
of `ℝⁿ`. The point `X` of the hyperboloid goes to the point of the ball with the coordinates `Xᵢ /
X₀`.

See more: thurston-gt3m-notes p.26
See more: thurston-gt3m-notes p.22 -/
def projectiveModel (n : ℕ) : sheet n ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 where
  toFun X := ⟨((X : Fin (n + 1) → ℝ) 0)⁻¹ • WithLp.toLp 2 fun i => (X : Fin (n + 1) → ℝ) i.succ, by
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg X.2.2.le,
      inv_mul_lt_one₀ X.2.2]
    exact mem_futureCone_iff_norm_lt.1 (sheet_subset_futureCone X.2)⟩
  invFun y := centralProjection ⟨_, cons_one_mem_futureCone y⟩
  left_inv X := by
    have h : Fin.cons 1 (((X : Fin (n + 1) → ℝ) 0)⁻¹ • fun i => (X : Fin (n + 1) → ℝ) i.succ) =
        ((X : Fin (n + 1) → ℝ) 0)⁻¹ • (X : Fin (n + 1) → ℝ) :=
      funext (Fin.cases (inv_mul_cancel₀ X.2.2.ne').symm fun _ => rfl)
    refine eq_of_smul_eq_smul (Real.sqrt_pos.2 (neg_pos.2 (cons_one_mem_futureCone _).1))
      (inv_pos.2 X.2.2) ((smul_inv_smul₀ ?_ _).trans h)
    exact (Real.sqrt_pos.2 (neg_pos.2 (cons_one_mem_futureCone _).1)).ne'
  right_inv y := by
    have h := Real.sqrt_pos.2 (neg_pos.2 (cons_one_mem_futureCone y).1)
    refine Subtype.ext (PiLp.ext fun i => ?_)
    have h1 (c a : ℝ) (hc : 0 < c) : (c⁻¹ * 1)⁻¹ * (c⁻¹ * a) = a := by
      rw [mul_one, inv_inv, mul_inv_cancel_left₀ hc.ne']
    exact h1 _ _ h
  continuous_toFun := by
    refine Continuous.subtype_mk (((continuous_apply 0).comp continuous_subtype_val).inv₀
      (fun X => X.2.2.ne') |>.smul ?_) _
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
      (continuous_apply i.succ).comp continuous_subtype_val)
  continuous_invFun := centralProjection.continuous.comp (Continuous.subtype_mk
    (continuous_pi (Fin.cases continuous_const fun i =>
      (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val)) _)

end Published3.Hyperbolic

end
