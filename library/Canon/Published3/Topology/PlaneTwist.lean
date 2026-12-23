/-
The isotopies of the plane that turn the circles about a point.
-/
import Canon.Published2.AmbientIsotopy.Flow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Twists of the plane

A twist of the plane turns every circle about a point in itself, each with a speed of its own.  When
the speed is an integer on an annulus and zero away from it, the annulus makes full turns.  In the
end its points are back at their places, and between the annulus and the resting points the plane
has been twisted: the end of the motion is a product of Dehn twists.

## Main definition

* `Published3.planeTwist c f hf`: the twist about `c` with the speeds `f`.
-/

open Published2 (AmbientIsotopy)
open scoped Manifold ContDiff

namespace Published3

/-- The motion that turns the circles about `c` with smooth speeds is smooth. -/
theorem contMDiff_turn (c : ℂ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × ℂ =>
      c + Complex.exp ((2 * Real.pi * p.1 * f (‖p.2 - c‖ ^ 2) : ℝ) * Complex.I) * (p.2 - c) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2 - c := contDiff_snd.sub contDiff_const
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ => 2 * Real.pi * p.1 * f (‖p.2 - c‖ ^ 2) :=
    (contDiff_const.mul contDiff_fst).mul (hf.comp (h1.norm_sq ℝ))
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℂ =>
      ((2 * Real.pi * p.1 * f (‖p.2 - c‖ ^ 2) : ℝ) : ℂ) * Complex.I :=
    (Complex.ofRealCLM.contDiff.comp h2).mul contDiff_const
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact (contDiff_const.add (h3.cexp.mul h1)).contMDiff

/-- The *twist* of the plane `ℂ` about the point `c` with the speeds `f`, an ambient isotopy.  It
turns every circle about `c` in itself: the circle with the squared radius `s` makes `f s`
anticlockwise turns in the unit of time, so that at the time `t` the point `c + w` is at
`c + exp (2 π i t f(‖w‖²)) w`.

Let `f` be the integer `n` on the segment `[b, b']` and zero on `[0, a]` and on `[d, ∞)`, where
`a < b ≤ b' < d`.  Then the annulus of the squared radii from `b` to `b'` makes `n` full turns
between the times `0` and `1`, and the points inside the circle of squared radius `a` and outside
the circle of squared radius `d` never move.  At the time `1` the plane has undergone an `n`-fold
Dehn twist about a circle of squared radius between `a` and `b`, and an opposite one about a circle
between `b'` and `d`.

See more: standard textbooks
Convention: the speeds are a function of the squared radius, which makes the twist smooth at `c` too; positive speeds turn anticlockwise; the time runs over the whole real line. -/
noncomputable def planeTwist (c : ℂ) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    AmbientIsotopy 𝓘(ℝ, ℂ) ℂ :=
  AmbientIsotopy.ofFlow
    { toFun t z := c + Complex.exp ((2 * Real.pi * t * f (‖z - c‖ ^ 2) : ℝ) * Complex.I) * (z - c)
      cont' := (contMDiff_turn c hf).continuous
      map_add' s t z := by
        have h : ∀ r : ℝ, ‖c + Complex.exp (r * Complex.I) * (z - c) - c‖ = ‖z - c‖ := fun r => by
          rw [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        rw [h, add_sub_cancel_left, ← mul_assoc, ← Complex.exp_add]
        push_cast
        ring_nf
      map_zero' z := by simp }
    (contMDiff_turn c hf)

end Published3
