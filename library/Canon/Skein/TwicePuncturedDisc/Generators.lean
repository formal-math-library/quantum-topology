/-
The loops around the holes of the twice-punctured disc as elements of its skein algebra.
-/
import Canon.Skein.Algebra
import Canon.Skein.TwicePuncturedDisc.Loops
import Canon.Skein.TwicePuncturedDisc.Orientation
import Canon.Lemmas.Skein.BandTriple
import Canon.Lemmas.Skein.TwicePuncturedDisc.Loops

/-!
# The elements `x₁`, `x₂`, `y` of the skein algebra of the twice-punctured disc

Lê singles out three simple closed curves in the twice-punctured disc: a loop `x₁` around the
first hole, a loop `x₂` around the second hole and a loop `y` around both.  Each of them, taken
at a fixed height with the vertical framing, is a framed knot in the thickened disc, and its
class is an element of the Kauffman bracket skein algebra of the disc, written with the same
letter.  These are the three elements in which the product-to-sum formula for Chebyshev-threaded
curves is expressed.

## Main definitions

* `Skein.TwicePuncturedDisc.generator R A`: the elements `x₁`, `x₂`, `y` of the skein algebra
  over `R` at the parameter `A`.
-/

open TopologicalSpace

noncomputable section

namespace Skein.TwicePuncturedDisc

/-- The elements `x₁`, `x₂` and `y` of the Kauffman bracket skein algebra of the twice-punctured
disc over the commutative ring `R`, at the unit `A`: the classes of the framed knots swept out by
the bands `firstLoop`, `secondLoop` and `outerLoop`, which run once around the first hole, around
the second hole and around both holes, at the height `0` and with the vertical framing.

See more: le-roots-of-unity p.11
Convention: `generator R A 0`, `generator R A 1`, `generator R A 2` are `x₁`, `x₂`, `y`; the skein algebra is that of the interior of the disc, whose thickening is its product with the line of heights, as for `Skein.TwicePuncturedDisc.firstLoop`. -/
def generator (R : Type*) [CommRing R] (A : Rˣ) (i : Fin 3) : SkeinAlgebra orientation R A :=
  SkeinModule.mk (thickenedOrientation orientation) R A
    ⟨bandSet fun _ : Fin 1 => ![firstLoop, secondLoop, outerLoop] i, 1, _,
      IsBandFamily.fin_three isBandFamily_firstLoop isBandFamily_secondLoop isBandFamily_outerLoop
        i, rfl⟩

end Skein.TwicePuncturedDisc
