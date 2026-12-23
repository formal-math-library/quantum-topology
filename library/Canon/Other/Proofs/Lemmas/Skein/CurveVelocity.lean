import Canon.Other.Proofs.Skein.FramedLink
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# The velocity of a curve in a vector space

In a normed space the velocity of a curve is its derivative.
-/

open scoped Manifold

namespace Canon

/-- In a normed space the velocity of a curve is its derivative. -/
theorem curveVelocity_eq_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ → E)
    (t : ℝ) : (curveVelocity 𝓘(ℝ, E) c t : E) = deriv c t := by
  show mfderiv 𝓘(ℝ) 𝓘(ℝ, E) c t (1 : ℝ) = _
  rw [mfderiv_eq_fderiv]
  exact fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := c) (x := t)

end Canon
