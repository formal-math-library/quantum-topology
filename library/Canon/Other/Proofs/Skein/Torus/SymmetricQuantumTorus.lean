import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Tactic.Ring
import Canon.Other.Proofs.Skein.QuantumTorus

/-!
# The symmetric part of the quantum torus

At the unit `q = A ^ 2` the quantum torus has the normalised monomials
`e(p, q) = A ^ (-p * q) * L ^ p * M ^ q`. The involution sending each monomial to the one with
opposite exponents cuts out the symmetric subalgebra, the target of the theorem of Frohman and
Gelca on the skein algebra of the torus.
-/

noncomputable section

namespace Canon.QuantumTorus

variable {R : Type*} [CommRing R]

/-- The linear map of the quantum torus negating both exponents of every monomial. -/
def monomialNegLinear (q : Rˣ) : QuantumTorus R q →ₗ[R] QuantumTorus R q :=
  (monomialBasis q).constr R fun x => monomial q (-x.1) (-x.2)

lemma monomialNegLinear_monomial (q : Rˣ) (a b : ℤ) :
    monomialNegLinear q (monomial q a b) = monomial q (-a) (-b) := by
  rw [← monomialBasis_apply, monomialNegLinear, Module.Basis.constr_basis]

lemma monomialNegLinear_mul (q : Rˣ) (x y : QuantumTorus R q) :
    monomialNegLinear q (x * y) = monomialNegLinear q x * monomialNegLinear q y := by
  have h : (LinearMap.mul R (QuantumTorus R q)).compr₂ (monomialNegLinear q) =
      (LinearMap.mul R (QuantumTorus R q)).compl₁₂ (monomialNegLinear q)
        (monomialNegLinear q) := by
    refine (monomialBasis q).ext fun i => (monomialBasis q).ext fun j => ?_
    obtain ⟨a, b⟩ := i
    obtain ⟨c, d⟩ := j
    simp only [monomialBasis_apply, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
      LinearMap.mul_apply', monomial_mul_monomial, map_smul, monomialNegLinear_monomial,
      neg_add, neg_mul_neg]
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

/-- The involution of the quantum torus that sends `M ^ a * L ^ b` to `M ^ (-a) * L ^ (-b)`.

-/
def inversion (q : Rˣ) : QuantumTorus R q →ₐ[R] QuantumTorus R q :=
  AlgHom.ofLinearMap (monomialNegLinear q)
    (by rw [← monomial_zero_zero, monomialNegLinear_monomial, neg_zero])
    (monomialNegLinear_mul q)

/-- The symmetric part of the quantum torus: the subalgebra of elements fixed by the involution
that inverts both generators.

-/
def symmetricSubalgebra (q : Rˣ) : Subalgebra R (QuantumTorus R q) :=
  AlgHom.equalizer (inversion q) (AlgHom.id R _)

/-- The normalised monomial `e(p, q) = A ^ (-p * q) * L ^ p * M ^ q` of the quantum torus in which
`L * M = A ^ 2 * M * L`.


-/
def weylMonomial (A : Rˣ) (p q : ℤ) : QuantumTorus R (A ^ 2) :=
  ((A ^ (-(p * q)) : Rˣ) : R) •
    (((L (A ^ 2) ^ p : (QuantumTorus R (A ^ 2))ˣ) : QuantumTorus R (A ^ 2)) *
      ((M (A ^ 2) ^ q : (QuantumTorus R (A ^ 2))ˣ) : QuantumTorus R (A ^ 2)))

/-- The symmetric element `e(p, q) + e(-p, -q)`, the image of the threaded `(p, q)` curve of the
torus under the isomorphism of Frohman and Gelca; at `(0, 0)` it is `2`.

-/
def symmetricMonomial (A : Rˣ) (p q : ℤ) : QuantumTorus R (A ^ 2) :=
  weylMonomial A p q + weylMonomial A (-p) (-q)

end Canon.QuantumTorus
