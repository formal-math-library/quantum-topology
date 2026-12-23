import Canon.Lemmas.Links2.ExternalProduct.TensorIso
import Canon.TensorCat.TC.Product

/-!
# The identity bimodule category of a Deligne tensor product

The identity bimodule category of `C ⊠ D` is the Deligne tensor product of the identity bimodule
categories of `C` and of `D`: the monoidal product of the 3-category of finite tensor categories
preserves identity 1-morphisms.

## Main definitions

* `Published2.ExternalProduct.regular`: the presentation of this product by `(c, d) ↦ c ⊠ d`.
-/

namespace Published2.ExternalProduct

open CategoryTheory MonoidalCategory TensorCat

universe w v u

variable {k : Type w} [Field k] {C D E : FinTensorCat.{w, v, u} k}

/-- Let `T` and `T'` be two presentations of the finite tensor category `E` as the Deligne tensor
product `C ⊠ D`, with a monoidal isomorphism `e` between their functors `⊠` and `⊠'`. Then the
identity bimodule category of `E` is the Deligne tensor product of the identity bimodule categories
of `C` and of `D`, by the functor `(m, n) ↦ m ⊠ n`, where `E` acts on the left by `T` and on the
right by `T'`: the comparison of the actions is
`(c ⊗ m) ⊠ (d ⊗ n) ≅ (c ⊠ d) ⊗ (m ⊠ n)` on the left and
`(m ⊗ c) ⊠ (n ⊗ d) ≅ (m ⊠ n) ⊗ (c ⊠ d) ≅ (m ⊠ n) ⊗ (c ⊠' d)` on the right.

See more: dsps-dualizable-tensor-categories p.42 -/
def regular (T T' : FinTensorCat.Product C D E) (e : T.functor ≅ T'.functor) [e.hom.IsMonoidal] :
    FinBimodCat.ExternalProduct (FinBimodCat.regular C) (FinBimodCat.regular D) T T'
      (FinBimodCat.regular E) where
  functor := Functor.curry.obj T.functor
  isDeligneTensorProduct := T.isDeligneTensorProduct
  leftIso c d m n := (Functor.Monoidal.μIso T.functor (c, d) (m, n)).symm
  rightIso m n c d := (Functor.Monoidal.μIso T.functor (m, n) (c, d)).symm ≪≫
    whiskerLeftIso (C := E.carrier) (T.functor.obj (m, n)) (e.app (c, d))
  leftIso_naturality f₁ f₂ g h := curry_δ_naturality_left T.functor f₁ f₂ g h
  rightIso_naturality g h f₁ f₂ := tensorIso_naturality e g h f₁ f₂
  leftIso_associativity a₁ a₁' a₂ a₂' m n := curry_δ_associativity T.functor a₁ a₁' m a₂ a₂' n
  leftIso_unitality m n := curry_δ_left_unitality T.functor m n
  rightIso_associativity m n b₁ b₁' b₂ b₂' := tensorIso_associativity e m b₁ b₁' n b₂ b₂'
  rightIso_unitality m n := tensorIso_unitality e m n
  middle a₁ a₂ m n b₁ b₂ := tensorIso_middle e a₁ m b₁ a₂ n b₂

end Published2.ExternalProduct
