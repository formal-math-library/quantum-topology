/-
Loops in the products `S¹ × S` that carry the closures of the ball.
-/
import Mathlib.Geometry.Manifold.ContMDiffMap
import Canon.Sutured.Models.BallClosureCurves

/-!
# Loops through the closures of the ball

For a point `s` of the surface the loop `S¹ × {s}` crosses `{-1} × S` once, and along it the
function dual to the surface turns at the constant rate one.

## Main results

* `Sutured.Test.productLoop`: the loop.
* `Sutured.Test.productLoop_inter_level`: its one crossing.
* `Sutured.Test.angularForm_productLoop`: the rate of the dual function along it.
* `Sutured.Test.range_productLoop_subset_sideInclusion`: where it lies.
-/

namespace Sutured.Test

open scoped Manifold ContDiff
open Set Topology Manifold

noncomputable section

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- The loop `S¹ × {s}`. -/
def productLoop (s : S) : C^∞⟮𝓡 1, Circle; 𝓡∂ 3, CircleTimes S⟯ :=
  ⟨fun z => circleTimesMk (z, s), contMDiff_circleTimesMk.comp (contMDiff_id.prodMk contMDiff_const)⟩

@[simp] theorem productLoop_apply (s : S) (z : Circle) : productLoop s z = circleTimesMk (z, s) :=
  rfl

/-- The loop is embedded. -/
theorem isEmbedding_productLoop (s : S) : IsEmbedding (productLoop s) :=
  Function.LeftInverse.isEmbedding (f := fun y => (circleTimesCoord y).1)
    (fun z => by simp)
    (continuous_fst.comp contMDiff_circleTimesCoord.continuous)
    (productLoop s).contMDiff.continuous

/-- The loop is the set of points over `s`. -/
theorem range_productLoop (s : S) :
    range (productLoop s) = {y | (circleTimesCoord y).2 = s} := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    simp
  · intro h
    exact ⟨(circleTimesCoord y).1, by
      rw [productLoop_apply, ← show (circleTimesCoord y).2 = s from h]
      exact circleTimesMk_coord y⟩

/-- Loops over different points are disjoint. -/
theorem disjoint_productLoop {s s' : S} (h : s ≠ s') :
    Disjoint (range (productLoop s)) (range (productLoop s')) := by
  rw [range_productLoop, range_productLoop, disjoint_left]
  exact fun y hy hy' => h (hy.symm.trans hy')

/-- The loop crosses `{-1} × S` in one point. -/
theorem productLoop_inter_level (s : S) :
    range (productLoop s) ∩ {y | (circleTimesCoord y).1 = Circle.exp Real.pi} =
      {circleTimesMk (Circle.exp Real.pi, s)} := by
  rw [range_productLoop]
  ext y
  constructor
  · rintro ⟨h2, h1⟩
    rw [← circleTimesMk_coord y]
    exact congrArg circleTimesMk (Prod.ext h1 h2)
  · rintro rfl
    simp

/-- Along the loop the dual function turns at the rate one, one turn in the time `2π`. -/
theorem angularForm_productLoop (s : S) (t : ℝ) :
    Manifold.angularForm (𝓡∂ 3) ballDual (productLoop s (Circle.exp t))
        (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun r : ℝ => productLoop s (Circle.exp r)) t (1 : ℝ)) =
      (2 * Real.pi)⁻¹ := by
  have hg : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ fun r : ℝ => productLoop s (Circle.exp r) :=
    (productLoop s).contMDiff.comp contMDiff_circleExp
  rw [angularForm_comp (hg.mdifferentiableAt (by simp)) (1 : ℝ)]
  have hc : (ballDual ∘ fun r : ℝ => productLoop s (Circle.exp r)) =
      fun r : ℝ => -Complex.exp ((Real.pi * (r / Real.pi) : ℝ) * Complex.I) := by
    funext r
    simp [ballDual, Circle.coe_exp, mul_div_cancel₀ r Real.pi_ne_zero]
  have hd : HasDerivAt (fun r : ℝ => r / Real.pi) (1 / Real.pi) t :=
    (hasDerivAt_id t).div_const Real.pi
  rw [hc, angularForm_neg_exp hd.differentiableAt.mdifferentiableAt (1 : ℝ)]
  have hv : mvfderiv 𝓘(ℝ, ℝ) (fun r : ℝ => r / Real.pi) t (1 : ℝ) = 1 / Real.pi := by
    show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => r / Real.pi) t (1 : ℝ) = _
    rw [mfderiv_eq_fderiv]
    show fderiv ℝ (fun r : ℝ => r / Real.pi) t (1 : ℝ) = _
    rw [hd.hasFDerivAt.fderiv]
    simp
  rw [hv]
  field_simp

/-- The velocity of the loop does not vanish. -/
theorem mfderiv_productLoop_ne_zero (s : S) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun r : ℝ => productLoop s (Circle.exp r)) t (1 : ℝ) ≠ 0 := fun h => by
  have h1 := angularForm_productLoop s t
  rw [h, angularForm_apply, map_zero, mul_zero, Complex.zero_im, mul_zero] at h1
  exact (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)) h1.symm

/-- A loop over a point off the disc lies in the product piece. -/
theorem range_productLoop_subset_sideInclusion {e : ℂ → S} (s : DiscComplement e) :
    range (productLoop (s : S)) ⊆ range (sideInclusion e) := by
  rintro _ ⟨z, rfl⟩
  refine ⟨(⟨Complex.arg z / Real.pi, ?_⟩, s), ?_⟩
  · constructor
    · rw [le_div_iff₀ Real.pi_pos]
      linarith [Complex.neg_pi_lt_arg (z : ℂ)]
    · rw [div_le_one Real.pi_pos]
      exact Complex.arg_le_pi _
  · simp [sideInclusion, mul_div_cancel₀ _ Real.pi_ne_zero, Circle.exp_arg]

end

end Sutured.Test
