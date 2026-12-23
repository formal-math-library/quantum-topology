/-
Kashiwara's canonical basis and the positivity of the geometric bases of the stated skein algebra
of the bigon.
-/
import Canon.Algebra.PositiveBasis
import Canon.Skein.Bigon
import Canon.Skein.StatedAlgebra
import Canon.QuantumGroup.OqSL2

/-!
# The canonical basis of the stated skein algebra of the bigon

The stated skein algebra of the bigon is isomorphic to the quantum coordinate ring
`O_{q²}(SL(2))`, by an isomorphism that sends the four single arcs to the generators, and it has a
coproduct, the splitting homomorphism along the middle line.  The statement below says that there
are exactly one such isomorphism and exactly one such coproduct, that the isomorphism carries the
canonical basis of parallel arcs onto Kashiwara's canonical basis, and that the two geometric
bases are positive for the product and for the coproduct.

The ground ring is any commutative ring `R` with a unit `r`, the square root of `q`; the source
works over the Laurent polynomials in `q^{1/2}` with integer coefficients.  The parameter of the
quantum coordinate ring is then `q² = r⁴`, and the coefficients `ℕ[q, q⁻¹]` are the values at
`q = r²` of the members of `LaurentPolynomial.nonneg ℤ`.

## Main statements

* `Skein.Bigon.image_basis_eq_kashiwaraBasis_and_positivity`: the proposition of Costantino
  and Lê.
-/

open scoped Manifold TensorProduct
open QuantumGroup

namespace Skein

namespace Bigon

/-- **Kashiwara's canonical basis and positivity in the bigon** (Costantino–Lê).

1. There is exactly one algebra isomorphism from the stated skein algebra of the bigon to
   `O_{q²}(SL(2))`, `q = r²`, that sends the single arcs with states `(+, +)`, `(+, -)`,
   `(-, +)`, `(-, -)`, the left state first, to the generators `a`, `b`, `c`, `d`; and there is
   exactly one coproduct: an algebra homomorphism to the tensor square, indexed by the left and
   the right half, that is the splitting homomorphism along the middle line of the bigon.
2. The image under this isomorphism `φ` of the canonical basis of parallel arcs is the set of the
   monomials `c ^ l a ^ m b ^ n` and `c ^ l d ^ m b ^ n`, `m ≥ 1`: Kashiwara's canonical basis.
   That these monomials are Kashiwara's upper global basis, over `ℤ[v, v⁻¹]` and after every base
   change, is `ComparisonTheorems.KashiwaraBasis.range_upperGlobal_eq_kashiwaraBasis`.
3. Let `𝔅` be the canonical basis or the basis of increasingly stated positively ordered
   diagrams.  The product of two elements of `𝔅` is a linear combination of elements of `𝔅` with
   coefficients in `ℕ[q, q⁻¹]`, the values at `q` of `LaurentPolynomial.nonneg ℤ`.
4. For both bases `𝔅`, the coproduct `Δ` of an element of `𝔅` is a linear combination, with
   coefficients in `ℕ[q, q⁻¹]`, of the tensors `x ⊗ y` with `x`, `y` in `𝔅`.

Catalogue: qt-prop-kashiwara-canonical-basis
Convention: the isomorphism of the source is read as the algebra isomorphism with the four values, and the coproduct as the algebra homomorphism given by the state sum along the middle line; the statement says that there is exactly one of each, and makes its claims for it.
First proved or stated (we believe): Kashiwara (1993), Global crystal bases of quantum groups (basis); Costantino, Lê (2019), Stated skein algebras of surfaces (bigon description); Korinman, Quesney (2019), Classical shadows of stated skein representations at odd roots of unity (isomorphism, independently). -/
theorem image_basis_eq_kashiwaraBasis_and_positivity (R : Type*) [CommRing R] (r : Rˣ) :
    (∃! φ : StatedSkein orientation R r ≃ₐ[R] OqSL2 R (r ^ 4),
      φ (arcs R r ![1] ![1]) = OqSL2.a ∧ φ (arcs R r ![1] ![-1]) = OqSL2.b ∧
        φ (arcs R r ![-1] ![1]) = OqSL2.c ∧ φ (arcs R r ![-1] ![-1]) = OqSL2.d) ∧
      (∃! Δ : StatedSkein orientation R r →ₐ[R] ⨂[R] _ : Fin 2, StatedSkein orientation R r,
        IsCoproduct R r Δ) ∧
      (∀ φ : StatedSkein orientation R r ≃ₐ[R] OqSL2 R (r ^ 4),
        φ (arcs R r ![1] ![1]) = OqSL2.a → φ (arcs R r ![1] ![-1]) = OqSL2.b →
          φ (arcs R r ![-1] ![1]) = OqSL2.c → φ (arcs R r ![-1] ![-1]) = OqSL2.d →
          φ '' canonicalBasis R r = OqSL2.kashiwaraBasis R (r ^ 4)) ∧
      (∀ 𝔅 ∈ ({canonicalBasis R r, positiveBasis R r} : Set (Set (StatedSkein orientation R r))),
        ∀ α ∈ 𝔅, ∀ β ∈ 𝔅,
          α * β ∈ Submodule.span
            ((LaurentPolynomial.nonneg ℤ).map (LaurentPolynomial.eval₂ (Int.castRingHom R) (r ^ 2))) 𝔅) ∧
      ∀ Δ : StatedSkein orientation R r →ₐ[R] ⨂[R] _ : Fin 2, StatedSkein orientation R r,
        IsCoproduct R r Δ →
        ∀ 𝔅 ∈ ({canonicalBasis R r, positiveBasis R r} : Set (Set (StatedSkein orientation R r))),
          ∀ α ∈ 𝔅,
            Δ α ∈ Submodule.span
              ((LaurentPolynomial.nonneg ℤ).map (LaurentPolynomial.eval₂ (Int.castRingHom R) (r ^ 2)))
              {z | ∃ x ∈ 𝔅, ∃ y ∈ 𝔅, z = PiTensorProduct.tprod R ![x, y]} :=
  sorry

end Bigon

end Skein
