import Canon.Lemmas.Links2.FrobeniusExtension.Multiplication

/-!
# The evaluation of a ring extension

A map `E : A → S` of `S`-`S`-bimodules, such as a conditional expectation, gives a pairing of the
ring `A` with itself, the map `a ⊗ b ↦ E (a b)` from `A ⊗_S A` to `S`.

## Main definition

* `Published2.evaluation f E`: this map.
-/

open CategoryTheory ModuleCat.Algebra Subfactor

universe w u

namespace Published2

variable {k : Type w} [CommRing k] {S A : Type u} [Ring S] [Ring A] [Algebra k S] [Algebra k A]

/-- The **evaluation** `A ⊗_S A → S`, `a ⊗ b ↦ E (a b)`, of a map `E : A → S` of
`S`-`S`-bimodules, such as a conditional expectation, for the ring extension `A/S` given by the
homomorphism `f : S → A`. It is a map of `S`-`S`-bimodules.

See more: standard notion (Bulacu and Torrecillas, On Frobenius and separable algebra extensions in monoidal
categories. Applications to wreaths, arXiv:1303.0802, Corollary 5.2 (viii)) -/
noncomputable def evaluation (f : S →ₐ[k] A) (E : algBimod f f ⟶ regularBimod k S) :
    bimodTensor (algBimod f f) (algBimod f f) ⟶ regularBimod k S :=
  extensionMul f ≫ E

end Published2
