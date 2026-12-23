/-
The canonical bifunctor of two linear categories to their Deligne product.
-/
import Canon.TensorCat.DeligneProduct

/-!
# The canonical bifunctor to the Deligne product

The Deligne product `K ⊠ L` of two linear categories over a field comes with a bilinear bifunctor
`(X, Y) ↦ X ⊠ Y`. In the construction `TensorCat.DeligneProduct`, whose objects are the finite
families of pairs, `X ⊠ Y` is the family with the single member `(X, Y)`.

## Main definition

* `Published.DeligneProduct.bifunctor k K L`: the functor `K × L ⥤ K ⊠ L`, `(X, Y) ↦ X ⊠ Y`.
-/

universe w v u₁ u₂

namespace Published.DeligneProduct

open CategoryTheory TensorCat

variable (k : Type w) [Field k]
  (K : Type u₁) [Category.{v} K] [Preadditive K] [Linear k K]
  (L : Type u₂) [Category.{v} L] [Preadditive L] [Linear k L]

/-- The canonical bifunctor `K × L ⥤ K ⊠ L` of two linear categories over a field `k` to their
Deligne product. It sends the objects `X` of `K` and `Y` of `L` to the object `X ⊠ Y`, and the
morphisms `f` and `g` to the morphism `f ⊠ g` given by the tensor `f ⊗ g`, an element of
`Hom(X, X') ⊗ₖ Hom(Y, Y') = Hom(X ⊠ Y, X' ⊠ Y')`.

Convention: the Deligne product is the completion of `K ⊗ₖ L` under finite direct sums; for semisimple categories with scalar endomorphisms of the simple objects, this is the product of abelian categories.

See more: muger-subfactors-categories-ii p.6
See more: egno-tensor-categories p.32 -/
def bifunctor : K × L ⥤ DeligneProduct k K L where
  obj Z := ⟨PUnit, fun _ => (Z.1, Z.2)⟩
  map {Z Z'} f _ _ := LinearProduct.homMk (p := (Z.1, Z.2)) (q := (Z'.1, Z'.2)) f.1 f.2
  map_id Z := (Mat_.embedding (LinearProduct k K L)).map_id (Z.1, Z.2)
  map_comp {Z₁ Z₂ Z₃} f g :=
    (Mat_.embedding (LinearProduct k K L)).map_comp
      (LinearProduct.homMk (p := (Z₁.1, Z₁.2)) (q := (Z₂.1, Z₂.2)) f.1 f.2)
      (LinearProduct.homMk (p := (Z₂.1, Z₂.2)) (q := (Z₃.1, Z₃.2)) g.1 g.2)

end Published.DeligneProduct
