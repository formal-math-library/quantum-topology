/-
The filtration of a quantum torus by the degree of the monomials.
-/
import Canon.Skein.QuantumTorus

/-!
# The degree filtration of a quantum torus

A homomorphism `ℓ : Λ → ℤ` gives each monomial `e a` of the quantum torus of `Λ` a degree, `ℓ a`.
The elements of degree at most `m` form a submodule, and these submodules are an increasing
filtration of the algebra.  With it one reads off the leading terms of a product.

## Main definitions

* `Published2.QuantumTorus.degreeFiltration q ω ℓ m`: the elements of degree at most `m`.
-/

namespace Published2.QuantumTorus

variable {R : Type*} [CommRing R] {Λ : Type*} [AddCommGroup Λ]

/-- The **degree filtration** of the quantum torus of the additive group `Λ`, for a degree
`ℓ : Λ → ℤ`, a homomorphism: its term of index `m` is the submodule spanned by the monomials `e a`
of degree `ℓ a ≤ m`.

See more: standard textbooks -/
def degreeFiltration (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) (ℓ : Λ →+ ℤ) (m : ℤ) :
    Submodule R (Skein.QuantumTorus R q ω) :=
  Submodule.span R (Skein.QuantumTorus.e q ω '' {a | ℓ a ≤ m})

end Published2.QuantumTorus
