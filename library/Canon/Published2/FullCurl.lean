import Canon.Combinatorics.Young.ContentSum
import Canon.Lemmas.SymmetricFunction.SchurBasis

/-!
# The framing operator on symmetric functions

The full curl on `n` strands is the braid that turns the strands once around as one ribbon. It is
central in the Hecke algebra, so it acts by a scalar on each irreducible representation, and these
are labelled by the Young diagrams with `n` cells. Closed up in the annulus it gives the operator on
the positive part of the Homfly skein that changes the framing, and this part is the ring of
symmetric functions, the Schur functions being the closures of the idempotents.

## Main definitions

* `Published2.FullCurl.framingFactor u a b μ`: the scalar of a Young diagram.
* `Published2.FullCurl.framingOperator u a b`: the operator on symmetric functions.
-/

noncomputable section

namespace Published2.FullCurl

variable {R : Type*} [CommRing R]

/-- The *framing factor* of a Young diagram `μ` with `n` cells: the scalar by which the full curl on
`n` strands acts on the irreducible representation of `μ`, when a curl on one strand is the scalar
`u` and a crossing has the eigenvalues `a` and `-b`, the first of them on the representation of the
diagram of one row. It is `u ^ n * a ^ (n (n - 1) / 2 + c) * b ^ (n (n - 1) / 2 - c)`, where `c` is
the sum of the contents `j - i` of the cells; the two exponents are natural numbers.

See more: aiston-morton-idempotents-hecke p.18
Convention: the source has three invertible parameters `x`, `v`, `s`, for which `u = x v⁻¹`, `a = x s` and `b = x s⁻¹`, and the factor is `x ^ (n ^ 2) v ^ (-n) s ^ (2 c)`; here the parameters are elements of a commutative ring and need not be invertible. -/
def framingFactor (u a b : R) (μ : YoungDiagram) : R :=
  u ^ μ.card * a ^ (μ.card.choose 2 + μ.contentSum).toNat * b ^ (μ.card.choose 2 - μ.contentSum).toNat

/-- The *framing operator* on symmetric functions with coefficients in a commutative ring, which
applies the full curl to the strands: the linear map that multiplies each Schur function `s_μ` by
the framing factor of `μ`.

See more: maulik-stable-pairs-homfly p.15
Convention: the source has `u = v⁻¹`, `a = s` and `b = s⁻¹`, so that its factor is `v ^ (-|μ|) s ^ (κ_μ)`, and writes `Q_μ` for the element of the skein that stands for `s_μ`. -/
def framingOperator (u a b : R) : MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R :=
  (SymmetricFunction.schurBasis R).constr R fun μ =>
    framingFactor u a b μ • SymmetricFunction.schur R μ

end Published2.FullCurl

end
