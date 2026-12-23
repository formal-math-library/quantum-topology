import Canon.Lemmas.Links2.FrobeniusExtension.Duality
import Canon.Subfactor.BimodCat
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# A Frobenius extension is self-dual

For a Frobenius extension `A/S` with Frobenius system `(E, x, y)` the ring `A`, as a bimodule over
`S`, is its own dual in the tensor category of `S`-`S`-bimodules.

## Main definition

* `Published2.FrobeniusSystem.exactPairing`: the duality of `A` with itself.
-/

open CategoryTheory MonoidalCategory Subfactor

universe w u

namespace Published2.FrobeniusSystem

variable {k : Type w} [CommRing k] {S A : Type u} [Ring S] [Ring A] [Algebra k S] [Algebra k A]
  {f : S →ₐ[k] A}

/-- **Self-duality of a Frobenius extension**: for a Frobenius system `(E, x, y)` of the ring
extension `A/S`, the `S`-`S`-bimodule `A` is its own dual in the tensor category of
`S`-`S`-bimodules, with the evaluation `a ⊗ b ↦ E (a b)` and the coevaluation
`1 ↦ ∑ x i ⊗ y i`.

See more: standard notion (Bulacu and Torrecillas, On Frobenius and separable algebra extensions in monoidal
categories. Applications to wreaths, arXiv:1303.0802, Corollary 5.2 (i), (viii); Heunen, Vicary,
Categorical Quantum Mechanics (lecture notes), Theorem 5.15) -/
@[instance_reducible]
noncomputable def exactPairing (F : FrobeniusSystem f) :
    @ExactPairing (BimodCatB k S) _ _ (algBimod f f) (algBimod f f) where
  coevaluation' := F.coevaluation
  evaluation' := evaluation f F.hom
  coevaluation_evaluation' := F.zigzag_left
  evaluation_coevaluation' := F.zigzag_right

end Published2.FrobeniusSystem
