import Canon.Published2.QuantumTorus.MonomialBasis
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Quantum tori and surfaces that are cut into pieces

A triangulated surface has a quantum torus, whose monomials have integer weights of the edges as exponents. If
the surface is cut along edges of the triangulation, then a weight of its edges gives a weight of the edges
of every piece, and the quantum torus of the surface maps to the tensor product of the quantum tori of the
pieces.

## Main definitions

* `Published2.QuantumTorus.cuttingMap ω form form' f`: this map, for any family of maps `f i` between the
  groups of exponents.
-/

open Skein
open scoped TensorProduct

namespace Published2.QuantumTorus

variable {k : Type*} [CommRing k] (ω : kˣ) {E : Type*} [AddCommGroup E] (form : E →+ E →+ ℤ)
  {ι : Type*} {L : ι → Type*} [∀ i, AddCommGroup (L i)] (form' : ∀ i, L i →+ L i →+ ℤ) (f : ∀ i, E →+ L i)

/-- The map from the quantum torus of a triangulated surface to the tensor product of the quantum tori of the
pieces `i` into which the surface is cut. It is linear, and sends every monomial `X^a` to the tensor product
of the monomials `X^(f i a)`, where `f i a` is the weight that the weight `a` gives on the piece `i`.

See more: le-triangular p.27
See more: bonahon-wong-quantum-traces p.27
Convention: the weights are elements of any additive commutative groups with integer forms, and the `f i` any additive maps; if the form of the surface is the sum of the forms of the pieces, as it is for triangulations, then the map is a homomorphism of algebras. -/
noncomputable def cuttingMap :
    BasedQuantumTorus k ω form →ₗ[k] ⨂[k] i, BasedQuantumTorus k ω (form' i) :=
  (monomialBasis ω form).constr k fun a =>
    PiTensorProduct.tprod k fun i => BasedQuantumTorus.X ω (form' i) (f i a)

end Published2.QuantumTorus
