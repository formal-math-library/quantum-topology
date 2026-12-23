/-
The extension of a complex function by reflection in the real axis.
-/
import Mathlib.Analysis.Complex.Basic

/-!
# Extension by reflection

A complex function on the closed upper half-plane is extended to the plane by the symmetry
`f (conj z) = conj (f z)`.  By the reflection principle the extension of a function that is
continuous, holomorphic off the real axis and real on the real axis is holomorphic.

## Main definitions

* `Published3.schwarzExtension f`: the extension of `f` by reflection.
-/

open ComplexConjugate

namespace Published3

/-- The **Schwarz extension**, or extension by reflection, of a complex function `f` given on the
closed upper half-plane: the function on `ℂ` that is `f z` at the points `z` with `0 ≤ im z` and
`conj (f (conj z))` at the points with `im z < 0`.  The values of `f` below the real axis are not
used.

See more: Lebl, Guide to Cultivating Complex Analysis, Theorem 10.1.1 and its proof; Lebl, Tasty Bits of
Several Complex Variables, Theorem B.32 ; standard
Convention: on the real axis the extension is `f`, whether or not `f` is real there. -/
noncomputable def schwarzExtension (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if 0 ≤ z.im then f z else conj (f (conj z))

end Published3
