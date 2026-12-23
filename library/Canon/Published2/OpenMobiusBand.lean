import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.UnitInterval

/-!
# The open Möbius band

The open Möbius band is the strip `[0, 1] × ℝ` with its two edges glued by a half turn.  It is the
total space of a line bundle over the circle, the Möbius bundle, and the quotient of the plane by
the group that a glide reflection generates.

## Main definitions

* `Published2.OpenMobiusBand`: the open Möbius band, with the quotient map
  `Published2.OpenMobiusBand.mk` from the strip.
* `Published2.OpenMobiusBand.proj`: the projection of the Möbius bundle onto the circle.
* `Published2.OpenMobiusBand.core`: the core circle, the zero section of the Möbius bundle.
* `Published2.OpenMobiusBand.glide`: the glide reflection `(x, y) ↦ (x + 1, -y)` of the plane.
-/

open Real

namespace Published2

/-- The **open Möbius band**, the total space of the Möbius bundle: the quotient space of the strip
`[0, 1] × ℝ` by the equivalence relation that identifies `(0, t)` with `(1, -t)` for each real
number `t`.

See more: standard textbooks -/
def OpenMobiusBand : Type :=
  Quot fun p q : unitInterval × ℝ => p.1 = 0 ∧ q = (1, -p.2)

namespace OpenMobiusBand

instance : TopologicalSpace OpenMobiusBand :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- The quotient map of the strip `[0, 1] × ℝ` onto the open Möbius band.

See more: standard textbooks -/
def mk : unitInterval × ℝ → OpenMobiusBand :=
  Quot.mk _

/-- The projection of the **Möbius bundle**, from the open Möbius band onto the circle: the class
of `(s, t)` lies over the point `exp (2πis)` of the unit circle.

See more: standard textbooks
Convention: the circle is the unit circle of the complex plane, around which the interval with its end points identified is wound once, counterclockwise from `1`. -/
noncomputable def proj : OpenMobiusBand → Circle :=
  Quot.lift (fun p => Circle.exp (2 * π * p.1)) <| by
    rintro ⟨_, t⟩ _ ⟨rfl, rfl⟩
    simp

/-- The **core circle** of the open Möbius band, the zero section of the Möbius bundle: the point
`exp (2πis)` of the unit circle, for `0 ≤ s < 1`, goes to the class of `(s, 0)`.

See more: standard textbooks -/
noncomputable def core (z : Circle) : OpenMobiusBand :=
  mk (⟨Int.fract (Complex.arg z / (2 * π)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, 0)

/-- The **glide reflection** `(x, y) ↦ (x + 1, -y)` of the plane.  Its powers are the deck
transformations of the universal covering of the open Möbius band by the plane.

See more: clay-rolfsen-ordered-groups p.21 -/
def glide : ℝ × ℝ ≃ₜ ℝ × ℝ :=
  (Homeomorph.addRight 1).prodCongr (Homeomorph.neg ℝ)

end OpenMobiusBand

end Published2
