/-
The linking matrix of the surgery link of a word of Dehn twists.
-/
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The linking matrix of a word of Dehn twists

Let a surface in `ℝ³` have the Seifert pairing `V` on its first homology `A`.  Regluing `ℝ³` along
the surface by a word of Dehn twists is a surgery on a framed link, in which the curves of the
twists lie at different levels of a neighbourhood of the surface.  The linking matrix of this link
depends only on the homology classes of the curves and on the signs of the twists.

## Main definition

* `Published2.TwistWord.linkingMatrix V w`: the linking matrix for the word `w`.

The framed link itself is `Published2.layeredLink`, the pairing `Published2.IsSeifertPairing`.
-/

namespace Published2.TwistWord

/-- The **linking matrix of a word of Dehn twists** of a surface in `ℝ³` with the Seifert pairing
`V`. The `i`-th letter of the word `w` consists of the homology class `cᵢ` of the curve of a Dehn
twist and the sign `εᵢ` of the twist.  The curves lie above each other in the order of the letters.
So the entry `i j` is the value of `V` at the class of the lower curve and that of the upper one,
and the diagonal entry `i i` is the framing `V (cᵢ, cᵢ) - εᵢ`.

See more: standard textbooks
Convention: the first letter is the lowest; the sign `1` is that of the right-handed twist, for which the surgery has framing `-1` relative to the surface. -/
def linkingMatrix {A : Type*} [AddCommGroup A] (V : LinearMap.BilinForm ℤ A) {n : ℕ}
    (w : Fin n → A × ℤˣ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => V (w (min i j)).1 (w (max i j)).1 - if i = j then ((w i).2 : ℤ) else 0

end Published2.TwistWord
