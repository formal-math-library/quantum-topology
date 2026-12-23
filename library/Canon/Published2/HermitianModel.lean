/-
The model of hyperbolic 3-space by positive definite Hermitian matrices.
-/
import Canon.Hyperbolic.PoincareExtension
import Mathlib.Analysis.Matrix.PosDef

/-!
# The Hermitian matrices of the points of hyperbolic 3-space

A point of hyperbolic 3-space can be given by a positive definite Hermitian matrix of size two, up
to positive multiples, and then by exactly one of determinant one. A matrix `g` of `SL(2, ℂ)` sends
the matrix `H` to `g H gᴴ`. The matrices fixing the identity are those of `SU(2)`, so hyperbolic
3-space is the quotient `SL(2, ℂ)/SU(2)`.

## Main definitions

* `Published2.HermitianModel.toHermitian p`: the matrix of determinant one of the point `p` of the
  upper half-space.
* `Published2.HermitianModel.ofHermitian H hH`: the point of the upper half-space that the positive
  definite Hermitian matrix `H` represents.
-/

open ComplexConjugate Hyperbolic
open scoped ComplexOrder

noncomputable section

namespace Published2.HermitianModel

/-- The positive definite Hermitian matrix of determinant one that represents the point `(z, t)`
of the upper half-space model of hyperbolic 3-space: the matrix with rows `|z|² + t², z` and
`conj z, 1`, divided by `t`. It is `g gᴴ` for every matrix `g` of `SL(2, ℂ)` whose Möbius
transformation carries the point `(0, 1)` to `(z, t)`.

See more: standard textbooks
Convention: a matrix `g` of `SL(2, ℂ)` acts on Hermitian matrices by `H ↦ g H gᴴ`, and the matrix of the point `g p` is `g H gᴴ` for `H` the matrix of `p`; the other usual convention represents a point by the inverse of this matrix. -/
def toHermitian (p : UpperHalfSpace) : Matrix (Fin 2) (Fin 2) ℂ :=
  (p.t : ℂ)⁻¹ • !![((Complex.normSq p.z + p.t ^ 2 : ℝ) : ℂ), p.z; conj p.z, 1]

/-- The point of the upper half-space model of hyperbolic 3-space that a positive definite Hermitian
matrix `H` with entries `a, b` and `conj b, d` represents: the point `(b / d, √(a d - |b|²) / d)`.
It depends on `H` only up to positive multiples.

See more: standard textbooks
Convention: this is the inverse of `toHermitian`, so a matrix `g` of `SL(2, ℂ)` carries the point of `H` to the point of `g H gᴴ`. -/
def ofHermitian (H : Matrix (Fin 2) (Fin 2) ℂ) (hH : H.PosDef) : UpperHalfSpace :=
  UpperHalfSpace.mk (H 0 1 / H 1 1) (√H.det.re / (H 1 1).re)
    (div_pos (Real.sqrt_pos.2 (Complex.pos_iff.1 hH.det_pos).1)
      (Complex.pos_iff.1 hH.diag_pos).1)

end Published2.HermitianModel
