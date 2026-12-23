import Canon.Lemmas.KnotFloer.SurgeryFormula.SwapBasepoints

/-!
# Exchanging the two basepoints of a knot

The full knot complex `CFK^∞` of a knot `K` has two levels, `i` and `j`, that count how often a disc
runs over the first and the second basepoint. When the basepoints change their roles the orientation
of the knot is reversed, and the same complex with the levels exchanged is that of `-K`.

## Main definitions

* `Published3.exchangeBasepoints C`: the knot complex with the two levels exchanged.
-/

namespace Published3

open Finsupp KnotFloer

variable {G : Type*}

/-- The knot complex with **the roles of the two basepoints exchanged**: the full complex is the
same, and an element of the level `(i, j)` gets the level `(j, i)`. On the generators the Alexander
grading becomes `-A` and the Maslov grading becomes `M - 2 A`, and a term `U ^ k · y` of the
differential of `x` becomes `U ^ (k + A x - A y) · y`.

See more: ozsvath-szabo-knot-invariants p.19
Convention: over the field with two elements; the basis element `[x, a]` of the old full complex is `[x, a + A x]` in the new one. -/
noncomputable def exchangeBasepoints (C : KnotComplex G) : KnotComplex G where
  differential := linearCombination _ fun x => (C.differential (single x 1)).sum fun y f =>
    f.support.sum fun m => single y (MvPolynomial.monomial
      (single 0 ((m 0 : ℤ) + C.alexander x - C.alexander y).toNat) (f.coeff m))
  maslov x := C.maslov x - 2 * C.alexander x
  alexander x := -C.alexander x
  finite_generator := C.finite_generator
  differential_sq := C.swapDifferential_sq
  maslov_differential x y m hm := by
    have := C.swap.maslov_differential x y m hm
    simp only [KnotComplex.swap] at this
    omega
  alexander_differential := C.swap.alexander_differential

end Published3
