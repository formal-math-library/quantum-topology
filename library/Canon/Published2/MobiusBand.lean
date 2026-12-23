import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.UnitInterval

/-!
# The Möbius band

The Möbius band is the square `[0, 1] × [0, 1]` with its left and right edges glued by a half turn.
Its projection onto the circle is a fibre bundle whose fibre is the interval `[0, 1]`, and the
midpoints of the fibres form its core circle.

## Main definitions

* `Published2.MobiusBand`: the Möbius band, a compact surface with boundary, with the quotient map
  `Published2.MobiusBand.mk` from the square.
* `Published2.MobiusBand.proj`: its projection onto the circle.
* `Published2.MobiusBand.core`: its core circle.
-/

open Real

namespace Published2

/-- The **Möbius band**: the quotient space of the square `[0, 1] × [0, 1]` by the equivalence
relation that identifies `(0, t)` with `(1, 1 - t)` for each `t` in the unit interval.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.94.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §3.11, example (2); §113.1, Example (2);
§10.2 (central circle); Erickson, One-Dimensional Computational Topology (CS 598 JGE, 2023), Surface
Maps -/
def MobiusBand : Type :=
  Quot fun p q : unitInterval × unitInterval => p.1 = 0 ∧ q = (1, unitInterval.symm p.2)

namespace MobiusBand

instance : TopologicalSpace MobiusBand :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- The quotient map of the square `[0, 1] × [0, 1]` onto the Möbius band.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.94.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §3.11, example (2); §113.1, Example (2);
§10.2 (central circle); Erickson, One-Dimensional Computational Topology (CS 598 JGE, 2023), Surface
Maps -/
def mk : unitInterval × unitInterval → MobiusBand :=
  Quot.mk _

/-- The projection of the Möbius band onto the circle, a fibre bundle with fibre the interval
`[0, 1]`: the class of `(s, t)` lies over the point `exp (2πis)` of the unit circle.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.94.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §3.11, example (2); §113.1, Example (2);
§10.2 (central circle); Erickson, One-Dimensional Computational Topology (CS 598 JGE, 2023), Surface
Maps
Convention: the core circle is identified with the unit circle of the complex plane, around which the interval with its end points identified is wound once, counterclockwise from `1`. -/
noncomputable def proj : MobiusBand → Circle :=
  Quot.lift (fun p => Circle.exp (2 * π * p.1)) <| by
    rintro ⟨_, t⟩ _ ⟨rfl, rfl⟩
    simp

/-- The **core circle** of the Möbius band, which consists of the midpoints of the fibres: the point
`exp (2πis)` of the unit circle, for `0 ≤ s < 1`, goes to the class of `(s, 1 / 2)`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.94.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §3.11, example (2); §113.1, Example (2);
§10.2 (central circle); Erickson, One-Dimensional Computational Topology (CS 598 JGE, 2023), Surface
Maps -/
noncomputable def core (z : Circle) : MobiusBand :=
  mk (⟨Int.fract (Complex.arg z / (2 * π)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    ⟨1 / 2, by norm_num, by norm_num⟩)

end MobiusBand

end Published2
