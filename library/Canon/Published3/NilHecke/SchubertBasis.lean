/-
Schubert polynomials, and the nilHecke algebra written in the basis that they form.
-/
import Canon.Lemmas.Links3.NilHecke.Schubert
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Schubert polynomials

The Schubert polynomial of a permutation `w` of `n + 1` letters is `𝔖_w = ∂_{w⁻¹ w₀} x^δ`, where
`w₀` is the longest permutation and `x^δ` is the monomial `x₀ⁿ x₁ⁿ⁻¹ ⋯ x_{n-1}`.  The Schubert
polynomials are a basis of the ring of polynomials in `n + 1` variables over its subring of
symmetric polynomials.  The nilHecke algebra acts on polynomials by maps that are linear over the
symmetric polynomials, and so this basis turns its elements into matrices.

## Main definitions

* `Published3.schubertPolynomial R w`: the Schubert polynomial of `w`.
* `Published3.schubertBasis R n`: the basis of the Schubert polynomials.
* `Published3.nilHeckeMatrix R n`: the nilHecke algebra as matrices over the symmetric polynomials.
-/

noncomputable section

namespace Published3

open Equiv MvPolynomial

variable (R : Type*) [CommRing R] [IsDomain R]

/-- The **Schubert polynomial** of Lascoux and Schützenberger of a permutation `w` of `n + 1`
letters: `𝔖_w = ∂_{w⁻¹ w₀} x^δ`, where `x^δ = x₀ⁿ x₁ⁿ⁻¹ ⋯ x_{n-1}`, the permutation `w₀` is the
longest one, which reverses the order of the letters, and `∂_v` is the divided difference operator
of the permutation `v`.

See more: lauda-categorification-quantum-sl2 p.16
Convention: variables and letters are numbered from `0`; the coefficients are any commutative ring `R` without zero divisors, in the source `ℤ`. -/
def schubertPolynomial {n : ℕ} (w : Perm (Fin (n + 1))) : MvPolynomial (Fin (n + 1)) R :=
  permutationDividedDifference R (w⁻¹ * Fin.revPerm) (∏ k : Fin (n + 1), X k ^ (n - (k : ℕ)))

variable (n : ℕ)

/-- The Schubert polynomials are independent over the symmetric polynomials. -/
theorem linearIndependent_schubertPolynomial :
    LinearIndependent (symmetricSubalgebra (Fin (n + 1)) R) (schubertPolynomial R (n := n)) :=
  linearIndependent_staircase R n

/-- The Schubert polynomials generate all polynomials over the symmetric polynomials. -/
theorem span_schubertPolynomial : ⊤ ≤ Submodule.span (symmetricSubalgebra (Fin (n + 1)) R)
    (Set.range (schubertPolynomial R (n := n))) :=
  span_staircase R n

/-- The **Schubert basis**: the polynomials in `n + 1` variables are a free module over the
symmetric polynomials, with the basis of the `(n + 1)!` Schubert polynomials `𝔖_w`.

See more: lauda-categorification-quantum-sl2 p.16
Convention: the coefficients are any commutative ring `R` without zero divisors, in the source `ℤ`. -/
def schubertBasis : Module.Basis (Perm (Fin (n + 1))) (symmetricSubalgebra (Fin (n + 1)) R)
    (MvPolynomial (Fin (n + 1)) R) :=
  .mk (linearIndependent_schubertPolynomial R n) (span_schubertPolynomial R n)

/-- The action of the nilHecke algebra on polynomials, by maps that are linear over the symmetric
polynomials. -/
def nilHeckeSymmetricAction : NilHeckeAlgebra R n →ₐ[R]
    Module.End (symmetricSubalgebra (Fin (n + 1)) R) (MvPolynomial (Fin (n + 1)) R) where
  toFun a := { NilHeckeAlgebra.polynomialRep R n a with map_smul' := polynomialRep_smul R a }
  map_one' := LinearMap.ext fun _ => by simp
  map_mul' _ _ := LinearMap.ext fun _ => by simp
  map_zero' := LinearMap.ext fun _ => by simp
  map_add' _ _ := LinearMap.ext fun _ => by simp
  commutes' _ := LinearMap.ext fun _ => by simp

/-- The **nilHecke algebra as matrices**: the homomorphism `φ` from the nilHecke algebra `NH_{n+1}`
to the matrices of size `(n + 1)!` over the symmetric polynomials that sends each element to the
matrix, in the Schubert basis, of its action on polynomials.  The generator `xᵢ` acts by
multiplication with the variable `xᵢ` and the generator `∂ⱼ` by the divided difference.

See more: lauda-categorification-quantum-sl2 p.17
Convention: rows and columns are numbered by permutations; the coefficients are any commutative ring `R` without zero divisors, in the source `ℤ`. -/
def nilHeckeMatrix : NilHeckeAlgebra R n →ₐ[R]
    Matrix (Perm (Fin (n + 1))) (Perm (Fin (n + 1))) (symmetricSubalgebra (Fin (n + 1)) R) :=
  ((LinearMap.toMatrixAlgEquiv (schubertBasis R n)).toAlgHom.restrictScalars R).comp
    (nilHeckeSymmetricAction R n)

end Published3

end
