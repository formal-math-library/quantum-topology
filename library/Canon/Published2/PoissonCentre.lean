/-
Hamiltonian derivations of the centre of a specialised algebra.
-/
import Mathlib.Algebra.Algebra.Defs

/-!
# The Poisson structure of the centre of a specialised algebra

Let `A_R` be a flat algebra over a commutative ring `R` and `A` its reduction modulo a scalar `h`,
for instance an algebra with a parameter `t` and its value at a root of unity `q`, with `h = t - q`.
For an element `z` of `A_R` with central reduction, the commutators with `z` are divisible by `h`,
and `x ↦ (z x - x z) / h` gives a derivation of `A`. On the centre it is the Hamiltonian derivation
`{z, ·}` of a Poisson structure.

## Main definitions

* `Published2.PoissonCentre.IsHamiltonianDerivation`: the derivation on the algebra, on its centre
  or on another subring.
-/

namespace Published2.PoissonCentre

variable {R B A Z : Type*} [CommRing R] [Ring B] [Algebra R B] [Ring A] [Ring Z]

/-- Let `π : B → A` be the reduction of an algebra `B` over `R` modulo the scalar `h`, and let
`f : Z → A` be a homomorphism of rings, such as the identity of `A` or the embedding of the centre.
The map `δ` of `Z` to itself is the **Hamiltonian derivation** of the element `z` of `B`, whose
reduction is central, if it is the map `π x ↦ π ((z x - x z) / h)` on the elements of `Z`.

See more: ganev-jordan-safronov p.30
Convention: the source has a flat algebra over the functions of a parameter `t`, `h = t - q` and the identity of `A`; the quotient by `h` is an element `c` with `z x - x z = h c`, whose reduction is unique for a flat algebra. -/
def IsHamiltonianDerivation (π : B →+* A) (h : R) (f : Z →+* A) (z : B) (δ : Z → Z) : Prop :=
  ∀ b x, π x = f b → ∃ c, z * x - x * z = h • c ∧ π c = f (δ b)

end Published2.PoissonCentre
