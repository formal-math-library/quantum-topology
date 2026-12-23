/-
The groups of the pretzel knots of type `(-2, 3, 2n + 1)`, with trace coordinates for their
characters.
-/
import Canon.CharacterVariety.Abelian
import Canon.CharacterVariety.CharRing
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.RingTheory.Nullstellensatz

/-!
# Pretzel knots of type `(-2, 3, 2n + 1)`

The group of the pretzel knot of type `(-2, 3, 2n + 1)` has two generators, a meridian `a` and an
element `w`, and one relation. So the traces of `a`, `w` and `a w` are coordinates for its
characters in `SL₂`.

## Main definitions

* `Published3.PretzelTwoThree.KnotGroup n`: the group.
* `Published3.PretzelTwoThree.traceMap n`: the map of the polynomials in three variables onto the
  universal character ring.
* `Published3.PretzelTwoThree.abelianIdeal n`: the ideal of the characters of abelian
  representations.
-/

namespace Published3.PretzelTwoThree

open CharacterVariety FreeGroup MvPolynomial

/-- The word `E = a w a⁻¹ w⁻¹ a⁻¹` in the letters `a = of 0` and `w = of 1`. -/
def wordE : FreeGroup (Fin 2) :=
  of 0 * of 1 * (of 0)⁻¹ * (of 1)⁻¹ * (of 0)⁻¹

/-- The word `F = a⁻¹ w⁻¹ a w a w⁻¹` in the letters `a = of 0` and `w = of 1`. -/
def wordF : FreeGroup (Fin 2) :=
  (of 0)⁻¹ * (of 1)⁻¹ * of 0 * of 1 * of 0 * (of 1)⁻¹

/-- The group of the **pretzel knot of type `(-2, 3, 2n + 1)`**: it has the generators `a`, a
meridian, and `w`, and the relation `wⁿ E = F wⁿ` with `E = a w a⁻¹ w⁻¹ a⁻¹` and
`F = a⁻¹ w⁻¹ a w a w⁻¹`.

See more: le-tran-aj-conjecture p.17 -/
def KnotGroup (n : ℤ) : Type :=
  PresentedGroup {of 1 ^ n * wordE * (wordF * of 1 ^ n)⁻¹}

instance (n : ℤ) : Group (KnotGroup n) :=
  inferInstanceAs (Group (PresentedGroup _))

/-- The generator `a` of the group, a meridian of the knot. -/
def a (n : ℤ) : KnotGroup n :=
  PresentedGroup.of 0

/-- The generator `w` of the group. -/
def w (n : ℤ) : KnotGroup n :=
  PresentedGroup.of 1

/-- The homomorphism from the polynomials in `x`, `y`, `z` to the universal `SL₂` character ring of
the pretzel knot of type `(-2, 3, 2n + 1)`. It sends `x`, `y` and `z` to the traces of the universal
representation at `a`, `w` and `a w`.

See more: le-tran-aj-conjecture p.20 -/
noncomputable def traceMap (n : ℤ) : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] CharRing ℂ (KnotGroup n) :=
  aeval ![CharRing.tr ℂ _ (a n), CharRing.tr ℂ _ (w n), CharRing.tr ℂ _ (a n * w n)]

/-- The ideal of the **characters of abelian representations** of the pretzel knot of type
`(-2, 3, 2n + 1)`: the polynomials in `x`, `y`, `z` that vanish at the values at `a`, `w` and `a w`
of all these characters.

See more: le-tran-aj-conjecture p.14 -/
noncomputable def abelianIdeal (n : ℤ) : Ideal (MvPolynomial (Fin 3) ℂ) :=
  vanishingIdeal ℂ ((fun χ => ![χ.1 (a n), χ.1 (w n), χ.1 (a n * w n)]) ''
    abelianCharacters (KnotGroup n))

end Published3.PretzelTwoThree
