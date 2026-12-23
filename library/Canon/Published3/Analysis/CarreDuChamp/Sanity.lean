/-
Tests for the carré du champ.
-/
import Canon.Published3.Analysis.CarreDuChamp
import Canon.Published3.Analysis.SecondOrderOperator
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Tests for the carré du champ

* If `L 1 = 0`, then `Γ(f, g) = ½ (L (f g) - f L g - g L f)`.
* For a second-order operator with symmetric leading coefficients it is `∑ aᵢⱼ Xᵢf Xⱼg`, whatever
  the terms of lower order are.
* For `L u = u''` on the line `Γ(x, x²) = 2 x`, and for the operator `L u = u' + 5 u` of first order
  the carré du champ is zero.
-/

namespace Published3

open Topology

/-- The usual formula, for an operator that kills the constants. -/
theorem carreDuChamp_of_map_one {X : Type*} {L : (X → ℝ) → X → ℝ} (hL : L 1 = 0) (f g : X → ℝ) :
    carreDuChamp L f g = (1 / 2 : ℝ) • (L (f * g) - f * L g - g * L f) := by
  ext x
  simp [carreDuChamp, hL]
  ring

/-- The carré du champ is symmetric. -/
theorem carreDuChamp_comm {X : Type*} (L : (X → ℝ) → X → ℝ) (f g : X → ℝ) :
    carreDuChamp L f g = carreDuChamp L g f := by
  ext x
  rw [carreDuChamp, carreDuChamp, mul_comm f g]
  ring

/-- The carré du champ of a second-order operator with symmetric leading coefficients, on functions
that are of class `C²` near the point. -/
theorem carreDuChamp_secondOrderOperator {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] {X : ι → E → E} {a : E → Matrix ι ι ℝ} {b : E → ι → ℝ} {c : E → ℝ} {f g : E → ℝ}
    {x : E} (hX : ∀ i, DifferentiableAt ℝ (X i) x) (ha : (a x).IsSymm) (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) :
    carreDuChamp (secondOrderOperator X a b c) f g x =
      ∑ i, ∑ j, a x i j * (fderiv ℝ f x (X i x) * fderiv ℝ g x (X j x)) := by
  have hd : ∀ {w : E → ℝ}, ContDiffAt ℝ 2 w x → ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ w y :=
    fun hw => (hw.eventually (by simp)).mono fun y hy => hy.differentiableAt two_ne_zero
  have hD : ∀ {w : E → ℝ}, ContDiffAt ℝ 2 w x → ∀ j,
      DifferentiableAt ℝ (fun y => fderiv ℝ w y (X j y)) x :=
    fun hw j => ((hw.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (hX j)
  have h1 : ∀ᶠ y in 𝓝 x, fderiv ℝ (f * g) y = f y • fderiv ℝ g y + g y • fderiv ℝ f y := by
    filter_upwards [hd hf, hd hg] with y hy hy'
    exact fderiv_mul hy hy'
  have h2 : ∀ i j, fderiv ℝ (fun y => fderiv ℝ (f * g) y (X j y)) x (X i x) =
      f x * fderiv ℝ (fun y => fderiv ℝ g y (X j y)) x (X i x) +
        fderiv ℝ g x (X j x) * fderiv ℝ f x (X i x) +
        (g x * fderiv ℝ (fun y => fderiv ℝ f y (X j y)) x (X i x) +
        fderiv ℝ f x (X j x) * fderiv ℝ g x (X i x)) := by
    intro i j
    have h3 : (fun y => fderiv ℝ (f * g) y (X j y)) =ᶠ[𝓝 x]
        fun y => f y * fderiv ℝ g y (X j y) + g y * fderiv ℝ f y (X j y) := by
      filter_upwards [h1] with y hy
      simp [hy]
    rw [h3.fderiv_eq, fderiv_fun_add ((hd hf).self_of_nhds.fun_mul (hD hg j))
        ((hd hg).self_of_nhds.fun_mul (hD hf j)),
      fderiv_fun_mul (hd hf).self_of_nhds (hD hg j), fderiv_fun_mul (hd hg).self_of_nhds (hD hf j)]
    simp
  have h3 : ∑ i, ∑ j, a x i j * (fderiv ℝ g x (X j x) * fderiv ℝ f x (X i x)) =
      ∑ i, ∑ j, a x i j * (fderiv ℝ f x (X i x) * fderiv ℝ g x (X j x)) := by
    simp only [mul_comm]
  have h4 : ∑ i, ∑ j, a x i j * (fderiv ℝ f x (X j x) * fderiv ℝ g x (X i x)) =
      ∑ i, ∑ j, a x i j * (fderiv ℝ f x (X i x) * fderiv ℝ g x (X j x)) := by
    rw [Finset.sum_comm]
    simp only [ha.apply]
  have h5 : secondOrderOperator X a b c 1 x = c x := by simp [secondOrderOperator]
  rw [carreDuChamp, h5]
  simp only [secondOrderOperator, h1.self_of_nhds, add_apply, smul_apply, smul_eq_mul, h2, mul_add,
    Finset.sum_add_distrib, h3, h4, mul_left_comm _ (f x), mul_left_comm _ (g x),
    ← Finset.mul_sum, Pi.mul_apply]
  ring

/-- For `L u = u''` on the line `Γ(x, x²) = 2 x`. -/
theorem carreDuChamp_line :
    carreDuChamp (fun u => deriv (deriv u)) (fun x : ℝ => x) (fun x => x ^ 2) 3 = 6 := by
  have h1 : deriv ((fun x : ℝ => x) * fun x => x ^ 2) = fun x => 3 * x ^ 2 := by
    ext x
    rw [show ((fun x : ℝ => x) * fun x => x ^ 2) = fun x => x ^ 3 by ext; simp; ring,
      (hasDerivAt_pow 3 x).deriv]
    norm_num
  have h2 : deriv (fun x : ℝ => x ^ 2) = fun x => 2 * x := by
    ext x
    rw [(hasDerivAt_pow 2 x).deriv]
    norm_num
  have h3 : deriv (1 : ℝ → ℝ) = 0 := funext fun x => deriv_const x 1
  simp [carreDuChamp, h1, h2, h3, ((hasDerivAt_pow 2 (3 : ℝ)).const_mul 3).deriv]
  norm_num

/-- For the operator `L u = u' + 5 u` of first order on the line the carré du champ is zero. -/
theorem carreDuChamp_first_order :
    carreDuChamp (fun u x => deriv u x + 5 * u x) (fun x : ℝ => x) (fun x => x) 1 = 0 := by
  have h1 : deriv ((fun x : ℝ => x) * fun x => x) 1 = 2 := by
    rw [show ((fun x : ℝ => x) * fun x => x) = fun x => x ^ 2 by ext; simp; ring,
      (hasDerivAt_pow 2 (1 : ℝ)).deriv]
    norm_num
  have h3 : deriv (1 : ℝ → ℝ) = 0 := funext fun x => deriv_const x 1
  simp [carreDuChamp, h1, h3]
  norm_num

end Published3
