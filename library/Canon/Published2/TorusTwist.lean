/-
The Dehn twists of the torus along a factor.
-/
import Mathlib.Analysis.Complex.Circle

/-!
# Dehn twists of the torus

The torus `S¹ × S¹` is cut open along the circle `S¹ × {1}`, one side of the cut is turned `n` full
times, and the two sides are glued together again.  When the turning is spread evenly over the
second factor, the map obtained is a group automorphism of the torus.

## Main definitions

* `Published2.TorusTwist.twist n`: the `n`-fold Dehn twist `(a, b) ↦ (bⁿ a, b)` of the torus.
-/

namespace Published2.TorusTwist

/-- The **`n`-fold Dehn twist of the torus** `S¹ × S¹` along the circle `S¹ × {1}`: the
homeomorphism `(a, b) ↦ (bⁿ a, b)`.  It turns the circle `S¹ × {b}` by `n` times the angle of `b`.
So it carries `S¹ × {1}` identically to itself, and the circle `{1} × S¹` to the curve
`b ↦ (bⁿ, b)`, which also runs `n` times along `S¹ × {1}`.

See more: standard textbooks
Convention: the turning is spread evenly over the torus and not confined to an annulus; for the orientation of the torus as a product the twist is right-handed for `n = 1`. -/
noncomputable def twist (n : ℤ) : Circle × Circle ≃ₜ Circle × Circle where
  toFun p := (p.2 ^ n * p.1, p.2)
  invFun p := (p.2 ^ (-n) * p.1, p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end Published2.TorusTwist
