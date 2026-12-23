import Canon.QHolonomic.CharacteristicVariety
import Canon.QHolonomic.TorusAction
import Mathlib.RingTheory.Nullstellensatz

/-!
# The characteristic variety of a sequence in the plane

The characteristic variety of a sequence `f` that satisfies linear recurrences over the quantum
torus is a subset of the torus `(ℂˣ)²`.  For comparison with the deformation variety of a knot it
is replaced by its closure in the plane `ℂ²`.

## Main definition

* `Published3.QHolonomic.planeCharacteristicVariety φ t ht f`: the Zariski closure in `ℂ²` of the
  characteristic variety of the recurrence ideal of `f`.
-/

namespace Published3.QHolonomic

open _root_.QHolonomic

/-- The **characteristic variety** of a sequence `f : ℤ → R` as a subset of the plane: the Zariski
closure in `ℂ²` of the characteristic variety of its recurrence ideal, a subset of `(ℂˣ)²`.  Here
`φ` specialises the scalars so that `t` becomes a square root of `1`; for a sequence of Laurent
polynomials in `t` it is the value at `t = -1` or `t = 1`.

See more: garoufalidis-characteristic-deformation p.3
Convention: a sequence has all integers as its arguments, and `q = t ^ 2`. -/
def planeCharacteristicVariety {R : Type*} [CommRing R] (φ : R →+* ℂ) (t : Rˣ)
    (ht : φ t * φ t = 1) (f : ℤ → R) : Set (Fin 2 → ℂ) :=
  MvPolynomial.zeroLocus ℂ
    (MvPolynomial.vanishingIdeal ℂ (characteristicVariety φ t ht (recurrenceIdeal t f)))

end Published3.QHolonomic
