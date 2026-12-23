/-
Elements of the quantum torus of a seed with the expansion of a cluster monomial.
-/
import Canon.Cluster.QuantumSeed
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Pointed elements

In a quantum seed with exchange matrix `B` and monomials `z ^ m`, the variables of the quantum
torus that are attached to the exchangeable indices `j` are the monomials `z ^ (B e_j)`.  By the
separation formula of Fomin and Zelevinsky and its quantum version every cluster variable has in
every seed an expansion `∑ n, P n • (z ^ m * z ^ (B n))`, for an exponent `m`, its extended
`g`-vector, and a polynomial `P` with constant term `1`, its `F`-polynomial.  Elements with such an
expansion are called pointed.

## Main definitions

* `Published3.QuantumSeed.expansion S m P`: the element `∑ n, P n • (z ^ m * z ^ (B n))`.
* `Published3.QuantumSeed.IsPointedAt S m f`: the element `f` is pointed at `m`.
-/

noncomputable section

open Matrix

namespace Published3.QuantumSeed

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

/-- The element with the exponent `m` and the coefficients of the polynomial `P` in the quantum
torus of the seed `S`: the sum of the terms `P n • (z ^ m * z ^ (B n))`, where `B` is the exchange
matrix, over the exponents `n` of `P`.  This is the form in which the separation formula writes a
cluster variable with extended `g`-vector `m` and `F`-polynomial `P`.

See more: standard notion (the separation formula: Fomin and Zelevinsky, Cluster algebras IV, Corollary 6.3, and for quantum seeds Tran, F-polynomials in quantum cluster algebras)
Convention: the monomial `z ^ (B n)` stands for the product of the variables `z ^ (B e_j)`, `n j` of each, and is put to the right of `z ^ m`; another order multiplies the coefficients by powers of `v`, and leaves the constant term as it is. -/
def expansion (S : Cluster.QuantumSeed v F ex) (m : ι → ℤ) (P : MvPolynomial ex k) : F :=
  ∑ n ∈ P.support, P.coeff n • (S.M m * S.M (S.B *ᵥ fun j => (n j : ℤ)))

/-- The element `f` of the skew field of the seed `S` is **pointed** at the exponent `m`: it is the
monomial `z ^ m` plus a combination of finitely many terms `z ^ m * z ^ (B n)` with `n ≠ 0`.

See more: standard notion (Qin, Triangular bases in quantum cluster algebras and monoidal categorification conjectures, Section 3)
Convention: only finite sums are allowed, so that `f` lies in the quantum torus; exponents on the frozen indices are part of `m`. -/
def IsPointedAt (S : Cluster.QuantumSeed v F ex) (m : ι → ℤ) (f : F) : Prop :=
  ∃ P : MvPolynomial ex k, P.coeff 0 = 1 ∧ f = expansion S m P

end Published3.QuantumSeed

end
