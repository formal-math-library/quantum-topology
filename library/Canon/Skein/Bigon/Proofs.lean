/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Skein.Bigon.Statements
import Canon.Lemmas.Algebra.LaurentNonneg
import Canon.Lemmas.Skein.BigonPositivity
import Canon.Lemmas.Skein.BigonIso

/-!
# Kashiwara's canonical basis and positivity in the bigon: the proof

The proposition of Costantino and Lê on the geometric bases of the stated skein algebra of the
bigon, `Skein.Bigon.image_basis_eq_kashiwaraBasis_and_positivity`, from the isomorphism of the
stated skein algebra of the bigon onto `O_{q²}(SL(2))` and the coproduct of the bigon.
-/

open scoped Manifold TensorProduct
open QuantumGroup

namespace Skein

namespace Bigon

/-- **Kashiwara's canonical basis and positivity in the bigon** (Costantino–Lê): the proof.

Route: the proof of Proposition 3.10 of Costantino and Lê. Theorem 3.4 of the source (the stated
skein algebra of the bigon is `O_{q²}(SL(2))`, the four arcs going to `a`, `b`, `c`, `d`) is
`Skein.Bigon.exists_algEquiv_oqSL2`, and the coproduct of the source, the splitting homomorphism
along the middle line, is `Skein.Bigon.exists_isCoproduct`; with these two,
`Skein.Bigon.image_basis_eq_kashiwaraBasis_and_positivity_of_exists` gives the proposition, the
isomorphism and the coproduct being unique because the arcs generate the algebra and a coproduct is
prescribed on every stated tangle transverse to the middle line. The description of Kashiwara's
basis which the source quotes from [Ka, Proposition 9.1.1] is the definition
`QuantumGroup.OqSL2.kashiwaraBasis`; the observation that the canonical diagrams go to its monomials
is `Skein.Bigon.algEquiv_mk_arcs_one` with `Skein.Bigon.image_basis_one_eq_kashiwaraBasis`. Equation
(69) of the source, by which the positively ordered basis is the canonical basis up to powers of
`q`, is `Skein.Bigon.mk_arcs_neg_one_eq_smul`, and it carries the positivity from the canonical
basis to the positively ordered one (`Skein.Bigon.positivity_basis_neg_one`). Positivity of the
product is `Skein.Bigon.basis_one_mul_mem_span`, positivity of the coproduct is
`Skein.Bigon.triangularDecomposition_basis_one_mem_span`.

Departures: Theorem 3.4 is not proved by comparing bases; the inverse of the map from
`O_{q²}(SL(2))` is built from a counit (`Skein.Bigon.exists_counit`: the state sum of Bonahon and
Wong for the biangle, read on the collar of a stated tangle of the strip in a box, is an isotopy
invariant `Skein.Bigon.exists_isBracket` which satisfies the four defining relations,
`Skein.Bigon.IsBracket.exists_linearMap_of_positions`), from the coproduct, and from the fact that
the parallel arcs span the stated skein module (`Skein.Bigon.span_arcs_eq_top`), by
`Skein.Bigon.exists_algEquiv_oqSL2_of_counit`; the coproduct comes from the cut theorem for a
surface cut along an arc (`Skein.IsWallCut.existsUnique_linearMap_finsum_lifts`, the splitting
theorem of Lê) through `Skein.Bigon.exists_isCoproduct_of_cut`; equation (69) is not taken from the
height exchange of Lemma 2.4 of the source but from one skein relation and the trivial arc relations
for two arcs (`Skein.Bigon.exists_heightExchange`), carried to `n` arcs by the counit property of
the coproduct, and the exponent of `q` is not used; positivity of the product is not checked on the
sixteen pairs of generators but by bringing a product of two monomials of Kashiwara's basis to
normal form (`QuantumGroup.OqSL2.mul_mem_span_kashiwaraBasis`). -/
theorem image_basis_eq_kashiwaraBasis_and_positivity_proved (R : Type*) [CommRing R] (r : Rˣ) :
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
            ((LaurentPolynomial.nonneg ℤ).map (LaurentPolynomial.eval₂ (Int.castRingHom R) (r ^ 2)))
              𝔅) ∧
      ∀ Δ : StatedSkein orientation R r →ₐ[R] ⨂[R] _ : Fin 2, StatedSkein orientation R r,
        IsCoproduct R r Δ →
        ∀ 𝔅 ∈ ({canonicalBasis R r, positiveBasis R r} : Set (Set (StatedSkein orientation R r))),
          ∀ α ∈ 𝔅,
            Δ α ∈ Submodule.span
              ((LaurentPolynomial.nonneg ℤ).map
                (LaurentPolynomial.eval₂ (Int.castRingHom R) (r ^ 2)))
              {z | ∃ x ∈ 𝔅, ∃ y ∈ 𝔅, z = PiTensorProduct.tprod R ![x, y]} := by
  rw [LaurentPolynomial.map_eval₂_nonneg_int (r ^ 2)]
  exact image_basis_eq_kashiwaraBasis_and_positivity_of_exists R r (exists_algEquiv_oqSL2 R r)
    (exists_isCoproduct R r)

end Bigon

end Skein
