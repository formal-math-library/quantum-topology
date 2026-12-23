import Canon.Alexander.FoxCalculus
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The Fox Jacobian matrix

The relators of a group presentation are elements of a free group.  Their Fox derivatives with
respect to the generators form a matrix over the integral group ring of the free group, which is
used after its entries have been sent to a smaller ring, such as the ring of Laurent polynomials.

## Main definition

* `Published3.foxJacobian φ r`: the Fox Jacobian matrix of the relators `r i`, read in the ring
  `R` along the homomorphism `φ` from the free group to the multiplicative monoid of `R`.

Read in the group ring of the abelianised presented group it is the Alexander matrix
`Alexander.matrix` of the presentation.
-/

namespace Published3

variable {α ι R : Type*} [DecidableEq α] [Ring R]

/-- The **Fox Jacobian matrix** of a family of relators `r i`, elements of the free group `F` on
the generators `x j`, with its entries read in a ring `R`.  A homomorphism `φ` from `F` to the
multiplicative monoid of `R` extends to a ring homomorphism from the integral group ring `ℤ[F]` to
`R`, and the entry in row `i` and column `j` is the image of the Fox derivative `∂(r i)/∂x_j` under
it.  For the relators of a presentation of the group of a link by meridians, and the homomorphism
with value `t` in `ℤ[t, t⁻¹]` on every generator, it is the Fox Jacobian matrix of the link, whose
minors generate the elementary ideals of the Alexander module.

See more: boden-karimi-classical-results-alternating p.8
Convention: rows are relators, columns are generators; the derivatives are Fox's left derivatives, `∂(u v) = ∂u + u ∂v`; the source sends every generator to `t`, here the homomorphism and the ring are arbitrary. -/
noncomputable def foxJacobian (φ : FreeGroup α →* R) (r : ι → FreeGroup α) : Matrix ι α R :=
  Matrix.of fun i j =>
    MonoidAlgebra.lift ℤ R (FreeGroup α) φ
      (FreeGroup.foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) (r i)))

end Published3
