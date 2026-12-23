/-
The Jones–Wenzl skeins of the solid torus.
-/
import Canon.Skein.SolidTorusStacking
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# The Jones–Wenzl skeins of the solid torus

Inserting the Jones–Wenzl idempotent on `c` strands into `c` parallel copies of the core of the
solid torus and closing the strands up around the core gives the skein `S_c` of the solid torus.
In the algebra `R[α]` of the solid torus, where `α` is the core, it is the Chebyshev polynomial
of the second kind in the normalisation `S_0 = 1`, `S_1 = α`, `S_(c + 2) = α S_(c + 1) - S_c`:
Wenzl's recursion for the idempotents becomes this recursion for their closures
(`TemperleyLiebB.annularClosure_jonesWenzl`).  The polynomial is taken as the definition, so
that `S_c` is defined at every parameter, also where the idempotent does not exist.

## Main definitions

* `Skein.solidTorusJonesWenzlSkein R A c`: the skein `S_c`.
-/

open Polynomial

noncomputable section

namespace Skein

/-- The **Jones–Wenzl skein** `S_c` of the solid torus: the element of the skein module of the
solid torus `(S¹ × ℝ) × ℝ`, the skein algebra of the annulus, which is the Chebyshev polynomial
`S_c(α)` in the class `α` of the core, with `S_0 = 1`, `S_1 = α` and
`S_(c + 2) = α S_(c + 1) - S_c`.  When the Jones–Wenzl idempotent on `c` strands exists, this is
the closure of that idempotent around the core.

See more: frohman-gelca-lofaro-a-polynomial p.10
Convention: `S_c` is given by its standard polynomial form in the core, which equals the closure of the idempotent wherever this exists; the solid torus is the open one `(S¹ × ℝ) × ℝ`; any commutative ring `R` and unit `A` stand for `ℂ` and a `t` that is not a root of unity. -/
def solidTorusJonesWenzlSkein (R : Type*) [CommRing R] (A : Rˣ) (c : ℕ) :
    SkeinAlgebra annulusOrientation R A :=
  aeval (annulusCoreClass R A) (Chebyshev.S R c)

end Skein
