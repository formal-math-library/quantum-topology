/-
Sign vectors of points with respect to a family of affine functions, and their face order.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Defs
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Sign vectors

Finitely many affine functions on a real vector space cut it into cells: two points lie in the same
cell when each of the functions has the same sign at both of them.  So a cell is recorded by its
sign vector, and one cell lies in the closure of another when its sign vector arises from that of
the other by setting entries to zero.

## Main definitions

* `Published2.Arrangement.signVector f x`: the signs of the affine functions `f` at the point `x`.
* `Published2.Arrangement.IsFace σ τ`: the sign vector `σ` is a face of the sign vector `τ`.
-/

namespace Published2.Arrangement

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The *sign vector* (or covector) of the point `x` with respect to the affine functions `f i`.
Its entry number `i` tells on which side of the hyperplane `f i = 0` the point lies: it is the sign
`1`, `0` or `-1` of the value `f i x`.

See more: standard textbooks -/
noncomputable def signVector (f : ι → E →ᵃ[ℝ] ℝ) (x : E) (i : ι) : SignType :=
  SignType.sign (f i x)

/-- The *face order* (or conformal order) on sign vectors: `σ` is a face of `τ` when every entry of
`σ` that is not zero equals the entry of `τ` at the same place.

See more: standard textbooks -/
def IsFace (σ τ : ι → SignType) : Prop :=
  ∀ i, σ i ≠ 0 → σ i = τ i

end Published2.Arrangement
