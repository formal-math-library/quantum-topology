/-
The linking matrix of a cyclic chain of unknots.
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The linking matrix of a necklace

A necklace is a link of unknots that form a closed chain: each component is clasped once with the
next one, and the last one with the first.  Surgery on framed necklaces describes torus bundles over
the circle.

## Main definition

* `Published2.NecklaceMatrix.linkingMatrix a ε`: the linking matrix of the necklace with the
  framings `a i` and the clasps of the signs `ε i`.
-/

namespace Published2.NecklaceMatrix

/-- The **linking matrix of a framed necklace**, a cyclic chain of `n` unknots: the framings `a i`
are on the diagonal, and the clasp between the `i`-th component and the next one adds its sign
`ε i = ±1` to the two entries for these components.  All other entries are zero.

See more: standard notion (Boden, Chrisman, Karimi, The Gordon-Litherland pairing for links in thickened
surfaces, arXiv:2107.00426; Benedetti, Lectures on Differential Topology, arXiv:1907.10297 (after
Kirby–Melvin, 1994))
Convention: the component after the last one is the first one; for `n = 2` the two components have two clasps and the linking number `ε 0 + ε 1`, and for `n = 1` the only entry is the framing. -/
def linkingMatrix {n : ℕ} (a : Fin n → ℤ) (ε : Fin n → ℤˣ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦ if i = j then a i else
    (if finRotate n i = j then (ε i : ℤ) else 0) + if finRotate n j = i then (ε j : ℤ) else 0

end Published2.NecklaceMatrix
