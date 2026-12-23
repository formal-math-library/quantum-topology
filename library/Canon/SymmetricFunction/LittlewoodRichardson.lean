/-
Littlewood–Richardson coefficients.
-/
import Canon.SymmetricFunction.Schur
import Canon.Lemmas.SymmetricFunction.SchurBasis

/-!
# Littlewood–Richardson coefficients

The Schur functions form a basis of the symmetric functions over the integers, and the structure
constants of multiplication in this basis are the Littlewood–Richardson coefficients.

## Main definitions

* `SymmetricFunction.lrCoeff α β γ`: the coefficient `c^γ_(αβ)`.
-/

noncomputable section

namespace SymmetricFunction

/-- The Littlewood–Richardson coefficient `c^γ_(αβ)`: the coefficient of `s_γ` when the product
`s_α s_β` is expanded in the basis of Schur functions.

See more: lllz-mathematical-theory-topological p.10
See more: standard textbooks -/
def lrCoeff (α β γ : YoungDiagram) : ℤ :=
  (schurBasis ℤ).repr (schur ℤ α * schur ℤ β) γ

end SymmetricFunction
