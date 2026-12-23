import Canon.Published2.DeligneSwap

/-!
# The symmetry of the Deligne tensor product of bimodule categories

Exchanging the two factors of a Deligne tensor product of finite bimodule categories gives a Deligne
tensor product of the factors in the other order. This is the symmetry of the 3-category of finite
tensor categories, on 1-morphisms.

## Main definitions

* `Published2.DeligneSwap.external X`: a presentation of a bimodule category as `M ⊠ N` gives one as
  `N ⊠ M`.
-/

namespace Published2.DeligneSwap

open CategoryTheory MonoidalCategory TensorCat
open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {k : Type w} [Field k]

/-- The symmetry of the Deligne tensor product of finite bimodule categories: if `X` presents `P` as
`M ⊠ N`, by the functor `(m, n) ↦ m ⊠ n`, then `(n, m) ↦ m ⊠ n` presents `P` as `N ⊠ M`, where the
tensor categories that act on `P` are presented with their factors exchanged too.

See more: dsps-dualizable-tensor-categories p.42 -/
def external {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, v, u} k} {M : FinBimodCat k A₁ B₁}
    {N : FinBimodCat k A₂ B₂} {TA : FinTensorCat.Product A₁ A₂ A}
    {TB : FinTensorCat.Product B₁ B₂ B} {P : FinBimodCat k A B}
    (X : FinBimodCat.ExternalProduct M N TA TB P) :
    FinBimodCat.ExternalProduct N M (product TA) (product TB) P where
  functor := X.functor.flip
  isDeligneTensorProduct := X.isDeligneTensorProduct.flip
  leftIso a₂ a₁ n m := X.leftIso a₁ a₂ m n
  rightIso n m b₂ b₁ := X.rightIso m n b₁ b₂
  leftIso_naturality f₂ f₁ h g := by
    simp only [Functor.flip_obj_obj, Functor.flip_obj_map, Functor.flip_map_app,
      NatTrans.naturality_assoc, NatTrans.naturality]
    exact X.leftIso_naturality f₁ f₂ g h
  rightIso_naturality h g f₂ f₁ := by
    simp only [Functor.flip_obj_obj, Functor.flip_obj_map, Functor.flip_map_app,
      NatTrans.naturality_assoc, NatTrans.naturality]
    exact X.rightIso_naturality g h f₁ f₂
  leftIso_associativity a₂ a₂' a₁ a₁' n m := by
    simp only [Functor.flip_obj_obj, Functor.flip_obj_map, Functor.flip_map_app,
      NatTrans.naturality_assoc]
    exact X.leftIso_associativity a₁ a₁' a₂ a₂' m n
  leftIso_unitality n m := by
    simp only [Functor.flip_obj_obj, Functor.flip_obj_map, Functor.flip_map_app,
      NatTrans.naturality]
    exact X.leftIso_unitality m n
  rightIso_associativity n m b₂ b₂' b₁ b₁' := by
    simp only [Functor.flip_obj_obj, Functor.flip_obj_map, Functor.flip_map_app,
      NatTrans.naturality_assoc]
    exact X.rightIso_associativity m n b₁ b₁' b₂ b₂'
  rightIso_unitality n m := by
    simp only [Functor.flip_obj_obj, Functor.flip_obj_map, Functor.flip_map_app,
      NatTrans.naturality]
    exact X.rightIso_unitality m n
  middle a₂ a₁ n m b₂ b₁ := by
    simp only [Functor.flip_obj_obj, Functor.flip_obj_map, Functor.flip_map_app,
      NatTrans.naturality_assoc]
    exact X.middle a₁ a₂ m n b₁ b₂

end Published2.DeligneSwap
