import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Order.WithBot

/-!
# The Arf invariant of a quadratic form over `ZMod 2`

A quadratic form on a vector space `V` over the field with two elements is Mathlib's
`QuadraticForm (ZMod 2) V`: a function `Q : V → ZMod 2` whose polar form
`QuadraticMap.polar Q x y = Q (x + y) - Q x - Q y` is bilinear. The form is *proper* when it
vanishes on the radical of its polar form, and only then does it have an Arf invariant in
`ZMod 2`; for the other forms the value is the adjoined element `⊤`.

## Main definition

* `QuadraticForm.arfInvariant Q : WithTop (ZMod 2)` for `V` finite.

The value is computed by comparing how often `Q` takes the values `0` and `1`, so it is
decidable on explicit forms and involves no choice of basis. The file
`Canon/QuadraticForm/Arf/Sanity.lean` proves that it is the classical invariant: the sum of the
products `Q (a i) * Q (b i)` over a symplectic basis, the invariant of the form induced on the
quotient by the radical of the polar form, and `⊤` exactly for the forms that are not proper.
-/

namespace QuadraticForm

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

/-- The Arf invariant of a quadratic form `Q` over `ZMod 2` on a finite vector space, with values
in `WithTop (ZMod 2)`: it is `0` when `Q` takes the value `0` more often than the value `1`, it is
`1` when `Q` takes the value `1` more often, and it is `⊤` when both values are taken equally
often.

See more: klug-arf-proper-link p.10
See more: livingston-survey-knot-concordance p.7
Convention: the definition by the majority of the values is used, and the polar form may be degenerate; `⊤` is the value of the forms that are not proper, written as the symbol for infinity in the first cited page, where both values are taken equally often. -/
def arfInvariant (Q : QuadraticForm (ZMod 2) V) : WithTop (ZMod 2) :=
  if (Finset.univ.filter fun v => Q v = 1).card < (Finset.univ.filter fun v => Q v = 0).card then
    ((0 : ZMod 2) : WithTop (ZMod 2))
  else if (Finset.univ.filter fun v => Q v = 0).card < (Finset.univ.filter fun v => Q v = 1).card
  then ((1 : ZMod 2) : WithTop (ZMod 2))
  else ⊤

end QuadraticForm
