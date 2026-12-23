import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Fintype.Defs

/-!
# The flattening monomial

The 1-loop invariant of an ideal triangulation is the product of a determinant and of a monomial in
the shape parameters whose exponents are a combinatorial flattening.

## Main definitions

* `Published2.flatteningMonomial z f`: the monomial `∏ zᵢ^(f''ᵢ) (z''ᵢ)^(-fᵢ)`.
-/

namespace Published2

/-- The **flattening monomial** `z^f'' z''^(-f)`, the product of `zᵢ ^ f''ᵢ * z''ᵢ ^ (-fᵢ)` over the
tetrahedra, for the shapes `z`, with `z'' = 1 - z⁻¹`, and a flattening `(f, f', f'')`, three
integers for each tetrahedron.

See more: dimofte-garoufalidis-quantum-content-gluing p.4
Convention: `f i 0`, `f i 1`, `f i 2` are the numbers of the source for the edges with the parameters `z`, `z'`, `z''`; the shapes lie in any field, and the numbers are arbitrary. -/
def flatteningMonomial {ι K : Type*} [Fintype ι] [Field K] (z : ι → K) (f : ι → Fin 3 → ℤ) : K :=
  ∏ i, z i ^ f i 2 * (1 - (z i)⁻¹) ^ (-f i 0)

end Published2
