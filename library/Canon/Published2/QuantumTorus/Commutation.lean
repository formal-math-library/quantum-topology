/-
The twisting cocycle and the commutation factor of a quantum torus.
-/
import Canon.Skein.QuantumTorus

/-!
# The bicharacters of a quantum torus

The quantum torus `Skein.QuantumTorus R q ω` of an additive group `Λ` with an integer form `ω` has
a basis `e a`, `a : Λ`, and two families of scalars govern its product. The twisting cocycle
`c(a, b) = q ^ ω a b` appears in `e a * e b = c(a, b) • e (a + b)`. The commutation factor
`q ^ (ω a b - ω b a)` appears in `e a * e b = q ^ (ω a b - ω b a) • (e b * e a)`. Both are
bicharacters of `Λ`: they are multiplicative in each variable.

The balanced Chekhov–Fock algebra `Skein.BalancedChekhovFock R ω side` of a triangulated surface is
the quantum torus of the balanced weights with the Weil–Petersson form. There the scalars of two
balanced monomials are the values of these bicharacters at `Skein.weilPeterssonForm side`.

## Main definitions

* `Published2.QuantumTorus.cocycle q ω a b`: the twisting cocycle.
* `Published2.QuantumTorus.commutationFactor q ω a b`: the commutation factor.
-/

namespace Published2

namespace QuantumTorus

variable {R : Type*} [CommRing R] {Λ : Type*} [AddCommGroup Λ]

/-- The *twisting cocycle* of the quantum torus of the additive group `Λ` with the form `ω` and the
parameter `q`, at two elements `a` and `b` of `Λ`: the unit `q ^ ω a b` of the ground ring. It is
the scalar in the product `e a * e b = q ^ ω a b • e (a + b)` of two basis elements, so the quantum
torus is the group algebra of `Λ` twisted by it.

See more: berenstein-zelevinsky-quantum-cluster p.8
Convention: the exponent is the form `ω` itself, with no factor `1/2`, as for `Skein.QuantumTorus`; the source's parameter is the square of `q`. -/
def cocycle (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) (a b : Λ) : Rˣ :=
  q ^ ω a b

/-- The *commutation factor* of two basis elements `e a` and `e b` of the quantum torus of the
additive group `Λ` with the form `ω` and the parameter `q`: the unit `q ^ (ω a b - ω b a)` of the
ground ring, for which `e a * e b = q ^ (ω a b - ω b a) • (e b * e a)`. For a skew-symmetric form
it is `q ^ (2 * ω a b)`.

See more: berenstein-zelevinsky-quantum-cluster p.8 ; le-quantum-teichmuller-trace-map p.4
Convention: the factor multiplies the product `e b * e a` in the opposite order; the form need not be skew-symmetric; the parameter is the `q` of `e a * e b = q ^ ω a b • e (a + b)`, so that for a skew-symmetric form the factor is the power `ω a b` of `q ^ 2`, which is the parameter of the sources. -/
def commutationFactor (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) (a b : Λ) : Rˣ :=
  q ^ (ω a b - ω b a)

end QuantumTorus

end Published2
