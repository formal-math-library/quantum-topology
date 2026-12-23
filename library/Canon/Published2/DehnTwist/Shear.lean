/-
The Dehn twist of the annulus, seen on the strip that covers it.
-/
import Canon.Published2.DehnTwist.Band

/-!
# The shear that covers a Dehn twist

The strip `ℝ × [0, 1]` covers the annulus `S¹ × [0, 1]`, the point `(x, t)` lying over
`(exp (2πix), t)`.  The Dehn twist of the annulus lifts to the shear of the strip that pushes the
line at height `t` along itself by the share `f(t)` of a full turn.

## Main definition

* `Published2.DehnTwist.Profile.shear`: the shear `(x, t) ↦ (x + n f(t), t)`.
-/

noncomputable section

namespace Published2.DehnTwist.Profile

/-- The *shear* by `n` turns with angle function `f`: the homeomorphism `(x, t) ↦ (x + n f(t), t)`.
On the strip `0 ≤ t ≤ 1` it is the Dehn twist `(θ, t) ↦ (θ + 2π n f(t), t)` of the annulus, written
with a real angle `θ = 2πx`: it is the lift of the twist to the strip that fixes the lower edge.

See more: standard notion (Farb, Margalit, A Primer on Mapping Class Groups, 3.1.1; the twist map of the annulus, lifted to the strip)
Convention: `x` counts turns, so that it has period `1`; the shear is defined on the whole plane, where it fixes the points below the strip and moves those above it by `n` turns. -/
def shear (f : Profile) (n : ℤ) : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun p := (p.1 + n * f p.2, p.2)
  invFun p := (p.1 - n * f p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by
    have := f.contDiff.continuous
    fun_prop
  continuous_invFun := by
    have := f.contDiff.continuous
    fun_prop

end Published2.DehnTwist.Profile
