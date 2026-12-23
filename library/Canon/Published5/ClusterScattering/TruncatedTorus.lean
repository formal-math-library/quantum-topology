import Canon.Skein.QuantumTorus
import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The truncated quantum torus of an exchange matrix

Scattering diagrams are built degree by degree, in quotients of finite order.  For a quantum
parameter `q` these are quotients of the quantum torus of the exchange matrix: its monomials `X ^ n`
without negative exponents have the degree `∑ j, n j`, and those of degree greater than `N` are put
equal to zero.  What is left are the series of degree at most `N`.

## Main definitions

* `Published5.Scattering.exchangeForm`: the form of the exchange matrix on `N_uf`.
* `Published5.Scattering.TruncatedTorus`: the truncated quantum torus.
-/

namespace Published5.Scattering

variable {ι : Type*} {ex : Finset ι}

/-- The form `{·, ·}` of the fixed data on `N_uf = ℤ ^ ex`, given by the matrix `B` with
`B i j = {e j, e i}`: the value `{a, b}` is that of `b` on `p*(a) = B a`. -/
def exchangeForm (B : Matrix ι ex ℤ) : (ex → ℤ) →+ (ex → ℤ) →+ ℤ :=
  LinearMap.toAddMonoidHom'.comp
    (dotProductBilin ℤ ℤ ∘ₗ (B.submatrix Subtype.val id).mulVecLin).toAddMonoidHom

variable {k : Type*} [CommRing k]

/-- The monomial `X ^ n` without negative exponents in the quantum torus of the exchange matrix. -/
noncomputable def torusMonomial (B : Matrix ι ex ℤ) (q : kˣ) (n : ex →₀ ℕ) :
    Skein.QuantumTorus k q (exchangeForm B) :=
  Skein.QuantumTorus.e q (exchangeForm B) fun j => n j

/-- The **truncated quantum torus** of the exchange matrix `B` for the quantum parameter `q` and the
order `N`: the subalgebra of the quantum torus that is spanned by the monomials `X ^ n` with `n` in
`ℕ ^ ex`, modulo those of degree `∑ j, n j` greater than `N`.  Its elements are the sums
`∑ n, c n • X ^ n` over the `n` of degree at most `N`, with the product
`X ^ a * X ^ b = q ^ {a, b} • X ^ (a + b)`, which is `0` when `a + b` has a greater degree.

See more: fock-goncharov-cluster-ensembles p.32
See more: ghkk-canonical-bases-cluster p.18
See more: ghkk-canonical-bases-cluster p.19
Convention: the exponent of `q` is the value `{a, b}` of the form itself, as in the first source; the degree is that of the linear function `d(n) = ∑ j, n j`, as in `Cluster.ScatteringDiagram`; the matrix need not be skew-symmetric on `ex`, since the monomials of degree at most `N` are a basis for every `B`. -/
abbrev TruncatedTorus (B : Matrix ι ex ℤ) (q : kˣ) (N : ℕ) : Type _ :=
  RingQuot fun x y : Algebra.adjoin k (Set.range (torusMonomial B q)) =>
    (∃ n : ex →₀ ℕ, N < n.degree ∧ (x : Skein.QuantumTorus k q (exchangeForm B)) =
      torusMonomial B q n) ∧ y = 0

end Published5.Scattering
