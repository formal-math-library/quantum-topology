/-
The Milnor signatures of an admissible form.
-/
import Canon.Published2.AlgebraicConcordance.Admissible
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# Milnor signatures

A form with unimodular skew part has an isometric structure, the operator that turns the skew part
into the form.  If the form is admissible, the space splits over the real numbers into the primary
components of this operator.  The form has a signature on each of them, and these signatures are
invariants of the concordance class.

## Main definitions

* `Published2.AlgebraicConcordance.isometricStructure B hB`: the isometric structure of the form
  `B`.
* `Published2.AlgebraicConcordance.milnorSignature B hB z`: the signature of `B` at `z`.
-/

open Polynomial TensorProduct

noncomputable section

namespace Published2.AlgebraicConcordance

/-- The **isometric structure** of a bilinear form `B` whose skew part `A = B - Bᵗ` is unimodular:
the endomorphism `s` with `B (u, v) = A (s u, v)` for all `u` and `v`.

See more: cot-knot-concordance-whitney p.62
Convention: the intersection form that belongs to the Seifert form `B` is `B - Bᵗ`. -/
def isometricStructure {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (B : LinearMap.BilinForm R M) (hB : (B - B.flip).IsPerfPair) : Module.End R M :=
  (B - B.flip).toPerfPair.symm.toLinearMap ∘ₗ B

/-- The **Milnor signature** at `z` of the admissible bilinear form `B` over a subfield `F` of the
real numbers.  Let `s` be its isometric structure and `x = 2 s - 1`, the operator that takes the
skew part of `B` to its symmetric part.  Over the real numbers, this is the signature of the
symmetric part on the primary component of `x` for the eigenvalues `z` and `conj z`.  It vanishes
unless `z` is purely imaginary.

See more: standard notion (Bayer-Fluckiger, Isometries of lattices and Hasse principles, arXiv:2001.07094,
Section 26 (after Milnor, 1968), and J. Milnor, On isometries of inner product spaces, 1969)
Convention: Milnor's isometry is `t = (x - 1) / (x + 1)`, so that the imaginary axis is his unit circle; the signature of a real form is Mathlib's, `sigPos - sigNeg`. -/
def milnorSignature {F V : Type*} [Field F] [Algebra F ℝ] [AddCommGroup V] [Module F V]
    (B : LinearMap.BilinForm F V) (hB : IsAdmissible B) (z : ℂ) : ℤ :=
  let x : Module.End ℝ (ℝ ⊗[F] V) := (2 * isometricStructure B hB.1 - 1).baseChange ℝ
  let W := (aeval x (minpoly ℝ z)).maxGenEigenspace 0
  let Q : QuadraticForm ℝ W := (LinearMap.BilinMap.toQuadraticMap (B.baseChange ℝ)).restrict W
  (sigPos (M := W) Q : ℤ) - sigNeg (M := W) Q

end Published2.AlgebraicConcordance
