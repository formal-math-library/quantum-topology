/-
Multiplicatively linear homomorphisms of quantum tori and of their skew fields of fractions.
-/
import Canon.Lemmas.QuantumTorus.FractionField
import Canon.Lemmas.Skein.QuantumTorusLattice

/-!
# Multiplicatively linear homomorphisms of quantum tori

The quantum torus `Skein.QuantumTorus R q ω` of an additive group `Λ` with an integer form `ω` has
the basis `e a`, `a : Λ`, with `e a * e b = q ^ ω a b • e (a + b)`. An additive map `φ` between two
such groups gives the linear map `e a ↦ e (φ a)` of their quantum tori. It respects products when
`φ` carries the scalars `q ^ ω a b` of the first quantum torus to those of the second one.

For the quantum tori of two integer matrices `A` and `B`, with the normalized monomials
`x ^ k = e k` and `y ^ l = e l`, and for the additive map `k ↦ k H` of an integer matrix `H`, this is
the homomorphism `x ^ k ↦ y ^ (k H)`, which exists when `H B Hᵀ` is `A`, or a multiple of `A` that
the parameters make up for.

## Main definitions

* `Published2.QuantumTorus.multLinearHom φ h`: the multiplicatively linear homomorphism
  `e a ↦ e (φ a)` of quantum tori.
* `Published2.QuantumTorus.multLinearFractionHom φ h hφ`: its extension to the skew fields of
  fractions, for an injective `φ`.
-/

namespace Published2

namespace QuantumTorus

variable {R : Type*} [CommRing R] {q q' : Rˣ} {Λ Λ' : Type*} [AddCommGroup Λ] [AddCommGroup Λ']
  {ω : Λ →+ Λ →+ ℤ} {ω' : Λ' →+ Λ' →+ ℤ}

/-- The *multiplicatively linear homomorphism* of an additive map `φ` between the exponent groups
`Λ` and `Λ'` of two quantum tori: the homomorphism of `R`-algebras from the quantum torus of `Λ`,
with the form `ω` and the parameter `q`, to the quantum torus of `Λ'`, with the form `ω'` and the
parameter `q'`, that sends the basis element `e a` to the basis element `e (φ a)`, for every
`a : Λ`. The map `φ` has to be compatible with the two products:
`q' ^ ω' (φ a) (φ b) = q ^ ω a b` for all `a`, `b`.

See more: le-yu-quantum-traces-sl p.15 ; le-quantum-teichmuller-trace-map p.5
Convention: `q` and `q'` are those of `e a * e b = q ^ ω a b • e (a + b)`, so they stand for the square roots of the parameters `u ^ r` and `u` of commutation; the exponents lie in any additive groups with integer forms, and an integer matrix `H` enters through the additive map `k ↦ k H` on row vectors. -/
noncomputable def multLinearHom (φ : Λ →+ Λ')
    (h : ∀ a b, q' ^ ω' (φ a) (φ b) = q ^ ω a b) :
    Skein.QuantumTorus R q ω →ₐ[R] Skein.QuantumTorus R q' ω' :=
  Skein.QuantumTorus.lift (fun a => Skein.QuantumTorus.e q' ω' (φ a))
    (fun a b => by rw [Skein.QuantumTorus.e_mul_e, h, map_add])
    (by rw [map_zero, Skein.QuantumTorus.e_zero])

/-- The extension of the multiplicatively linear homomorphism of an injective additive map `φ` to
the skew fields of fractions of the two quantum tori, over a commutative domain `R`: the
homomorphism of `R`-algebras that sends a fraction `Q⁻¹ P` of elements of the first quantum torus to
the fraction `(ψ Q)⁻¹ (ψ P)`, for `ψ = multLinearHom φ h`. The injectivity of `φ` makes `ψ` injective,
so that the denominators do not vanish.

See more: le-quantum-teichmuller-trace-map p.19
Convention: the source extends the homomorphism of one matrix, its shear-to-skein map; here the additive map is any injective one that is compatible with the products. -/
noncomputable def multLinearFractionHom [IsDomain R] [UniqueSums Λ] [UniqueSums Λ'] (φ : Λ →+ Λ')
    (h : ∀ a b, q' ^ ω' (φ a) (φ b) = q ^ ω a b) (hφ : Function.Injective φ) :
    Skein.QuantumTorus.FractionField R q ω →ₐ[R] Skein.QuantumTorus.FractionField R q' ω' :=
  Skein.QuantumTorus.FractionField.map (multLinearHom φ h)
    (Skein.QuantumTorus.injective_of_forall_e (multLinearHom φ h).toLinearMap φ hφ
      fun _ => Skein.QuantumTorus.lift_e _ _ _ _)

end QuantumTorus

end Published2
