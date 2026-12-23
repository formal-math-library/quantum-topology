import Canon.Algebra.Polynomial.Arithmetic
import Canon.LinearAlgebra.Matrix.Elementary.ToLin
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.FieldTheory.Minpoly.Basic

noncomputable section

open Polynomial

namespace AdjoinRoot

variable {R : Type*} [CommRing R] {f : R[X]}

/-- **The standard (power) basis of `R[X]/(f)`.** For `f ∈ R[X]` of degree `ℓ` whose leading
coefficient is a unit, the `R`-basis `1, ξ, …, ξ^{ℓ-1}` of `E = R[X]/(f)`, `ξ = [X]_f`,
indexed by `Fin ℓ` (the `i`th vector is `ξ ^ i`). It is transported from Mathlib's power basis
`AdjoinRoot.powerBasis'` of the monic associate `f · lc(f)⁻¹` along Mathlib's isomorphism
`AdjoinRoot.algEquivOfAssociated`, which sends `root` to `root`. Over a field with `f ≠ 0` it
agrees with `(AdjoinRoot.powerBasis _).basis`. For `ℓ = 0` the basis is empty and `E = 0`.
See more: shoup-computational-intro, Example 13.30.
Catalogue: nt-ex-power-basis. -/
def standardBasis (hf : IsUnit f.leadingCoeff) :
    Module.Basis (Fin f.natDegree) R (AdjoinRoot f) :=
  ((powerBasis' (monic_mul_C_of_leadingCoeff_mul_eq_one hf.mul_val_inv)).basis.map
    (algEquivOfAssociated R _ f
      (associated_mul_unit_left f _
        (isUnit_C.mpr (Units.isUnit hf.unit⁻¹)))).toLinearEquiv).reindex
    (finCongr (natDegree_mul_C_of_isUnit (Units.isUnit hf.unit⁻¹) f))

/-- **The canonical representative `rep(α)` of a residue class `α ∈ R[X]/(f)`.** For
`f ∈ R[X]` whose leading coefficient is a unit, `rep(α)` is the unique `g ∈ R[X]` with
`deg g < deg f` and `α = [g]_f`: the remainder of any lift of `α` upon division by the monic
associate `f · lc(f)⁻¹` (Mathlib's `AdjoinRoot.modByMonicHom`). It is `R`-linear. If `ℓ = 0`,
then `E = 0` and `rep = 0`.
See more: shoup-computational-intro, §17.1, unnumbered (p. 466, prose).
Catalogue: nt-def-canonical-representative-of-a-residue-class-in-r-x-f. -/
def rep (hf : IsUnit f.leadingCoeff) : AdjoinRoot f →ₗ[R] R[X] :=
  modByMonicHom (monic_mul_C_of_leadingCoeff_mul_eq_one hf.mul_val_inv) ∘ₗ
    (Ideal.quotientEquivAlgOfEq R
      (Ideal.span_singleton_mul_right_unit (isUnit_C.mpr (Units.isUnit hf.unit⁻¹)) f) :
      AdjoinRoot (f * C (↑hf.unit⁻¹ : R)) ≃ₐ[R] AdjoinRoot f).symm.toLinearMap

end AdjoinRoot

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- It is the matrix, in Shoup's row convention
(`LinearMap.toMatrixRow`), of multiplication by `ξ = [X]_f` on
`R[X]/(f)` relative to the basis `1, ξ, …, ξ^{ℓ-1}`: row `i` is the coordinate vector of
`ξ · ξ^i`. For `ℓ = 0` it is the empty matrix.
See more: shoup-computational-intro, Example 14.1.
Catalogue: nt-def-companion-matrix. -/
def companionMatrix (f : R[X]) (hf : IsUnit f.leadingCoeff) :
    Matrix (Fin f.natDegree) (Fin f.natDegree) R :=
  Matrix.of fun i j =>
    if (i : ℕ) + 1 = f.natDegree then -(f.coeff j * ↑hf.unit⁻¹)
    else if (i : ℕ) + 1 = j then 1 else 0

end Polynomial
