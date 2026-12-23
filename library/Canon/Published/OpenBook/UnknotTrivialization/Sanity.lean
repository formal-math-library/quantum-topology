/-
Tests for the trivialization of the fibration of the complement of the unknot.
-/
import Canon.Published.OpenBook.UnknotTrivialization
import Mathlib.Topology.FiberBundle.IsHomeomorphicTrivialBundle

/-!
# Tests for the trivialization over the circle

* The trivialization is defined over the whole circle, and takes its stated values.
* So the angular fibration is a trivial bundle, and each page is an open disc.
* Near the edge of the disc the points of every page are near the unknot, at the point with the same
  coordinate.
-/

namespace Published.OpenBook.UnknotTrivializationSanity

open Metric Set Topology Filter

/-- Values: the trivialization takes the point `(a exp (is), b exp (it))`, with `b` positive, to the
angle `t` and to `a exp (is)`. -/
theorem unknotTrivialization_values (x : ↥(Knot.sphereUnknotᶜ)) {a b s t : ℝ} (hb : 0 < b)
    (h : x.1.1 = !₂[a * Real.cos s, a * Real.sin s, b * Real.cos t, b * Real.sin t]) :
    (unknotTrivialization x).1 = Circle.exp t ∧
      (unknotTrivialization x).2 = (a : ℂ) * Circle.exp s := by
  constructor
  · have h1 : (⟨x.1.1 2, x.1.1 3⟩ : ℂ) = (b : ℂ) * Circle.exp t := by
      rw [h, Circle.coe_exp]
      apply Complex.ext <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    show Circle.exp (Complex.arg _) = _
    rw [h1, Complex.arg_real_mul _ hb, Circle.exp_arg]
  · show (⟨x.1.1 0, x.1.1 1⟩ : ℂ) = _
    rw [h, Circle.coe_exp]
    apply Complex.ext <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The trivialization is defined over the whole circle. -/
theorem unknotTrivialization_baseSet : unknotTrivialization.baseSet = univ := rfl

/-- The angular fibration is a trivial bundle with fibre the open unit disc. -/
theorem isHomeomorphicTrivialFiberBundle_unknotFibration :
    IsHomeomorphicTrivialFiberBundle (ball (0 : ℂ) 1) unknotFibration :=
  ⟨unknotTrivialization.toOpenPartialHomeomorph.toHomeomorphOfSourceEqUnivTargetEqUniv rfl rfl,
    fun _ => rfl⟩

/-- Each page is homeomorphic to the open unit disc. -/
theorem nonempty_page_homeomorph (θ : Circle) :
    Nonempty (↥(unknotFibration ⁻¹' {θ}) ≃ₜ ball (0 : ℂ) 1) :=
  ⟨unknotTrivialization.preimageSingletonHomeomorph (mem_univ θ)⟩

/-- When the page coordinate tends to a point `w` of the unit circle, the point of the page tends to
the point `(w, 0)` of the unknot. -/
theorem tendsto_symm (θ w : Circle) :
    Tendsto (fun v : ball (0 : ℂ) 1 =>
        (unknotTrivialization.toOpenPartialHomeomorph.symm (θ, v) : ↥(Knot.sphereUnknotᶜ)).1.1)
      (comap Subtype.val (𝓝 (w : ℂ))) (𝓝 !₂[(w : ℂ).re, (w : ℂ).im, 0, 0]) := by
  have hc : Continuous (unknotTrivialization.point θ) := by
    unfold unknotTrivialization.point
    fun_prop
  have h := (hc.tendsto (w : ℂ)).comp (tendsto_comap (f := (Subtype.val : ball (0 : ℂ) 1 → ℂ)))
  have h1 : unknotTrivialization.point θ w = !₂[(w : ℂ).re, (w : ℂ).im, 0, 0] := by
    simp only [unknotTrivialization.point, Circle.norm_coe]
    simp
  exact h1 ▸ h

end Published.OpenBook.UnknotTrivializationSanity
