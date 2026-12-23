/-
The simple objects of the category of super vector spaces.
-/
import Canon.TensorCat.SVec

/-!
# The simple super vector spaces

The category of complex super vector spaces has two simple objects up to isomorphism, the lines: the
even line, which is the unit object, and the odd line.

## Main definitions

* `Published2.SimpleSuperSpace.line odd`: the simple super vector space of the given parity.
-/

open CategoryTheory MonoidalCategory TensorCat

namespace Published2.SimpleSuperSpace

/-- The **simple objects** of the category of complex super vector spaces, by their parity: the unit
object for `false` and the odd line, the fermion, for `true`.

See more: lan-kong-wen-modular-extensions p.20 -/
noncomputable def line : Bool → SVec.1
  | false => 𝟙_ SVec.1
  | true => SVec.fermion

end Published2.SimpleSuperSpace
