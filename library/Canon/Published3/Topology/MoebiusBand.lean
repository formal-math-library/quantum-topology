import Mathlib.Analysis.Complex.Circle

/-!
# The Möbius band in the solid torus

## Main definition

* `Published3.moebiusBand`: the Möbius band in the open solid torus `ℂ × S¹`.
-/

namespace Published3

/-- The **Möbius band** in the open solid torus `ℂ × S¹`: the set of the points `(r * u, u ^ 2)`,
where `r` is a real number and `u` a unit complex number. Over the point `w` of the circle it has
the real line through the two square roots of `w`, which makes half a turn when `w` goes once round
the circle. Its core is the circle `{0} × S¹`.

See more: standard textbooks
Convention: the open band, without boundary, in the open solid torus and with one of the two half twists; the compact band is its part in the solid torus over the closed unit disc. -/
def moebiusBand : Set (ℂ × Circle) :=
  Set.range fun p : ℝ × Circle => ((p.1 : ℂ) * p.2, p.2 ^ 2)

end Published3
