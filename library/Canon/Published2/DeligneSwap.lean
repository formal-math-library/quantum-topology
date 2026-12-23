import Canon.Lemmas.TensorCat.DeligneFlip
import Canon.TensorCat.TC.Product

/-!
# The symmetry of the Deligne tensor product

Exchanging the two factors of a Deligne tensor product of finite tensor categories gives a Deligne
tensor product of the factors in the other order. This is the symmetry of the 3-category of finite
tensor categories, on objects.

## Main definitions

* `Published2.DeligneSwap.product T`: a presentation of `E` as `C ⊠ D` gives one as `D ⊠ C`.
-/

namespace Published2.DeligneSwap

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u v₁ u₁ v₂ u₂ v₃ u₃

section Monoidal

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] {B : Type u₂} [Category.{v₂} B]
  [MonoidalCategory B] {P : Type u₃} [Category.{v₃} P] [MonoidalCategory P]

/-- The monoidal structure of a monoidal functor of two variables with the variables exchanged: its
structure morphism at `(b, a)` and `(b', a')` is that of `F` at `(a, b)` and `(a', b')`. -/
@[instance_reducible]
private def swapMonoidal (F : A × B ⥤ P) [F.Monoidal] :
    (CategoryTheory.Prod.swap B A ⋙ F).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Functor.Monoidal.εIso F
      μIso := fun X Y => Functor.Monoidal.μIso F X.swap Y.swap
      μIso_hom_natural_left := fun f Z => μ_natural_left F (Prod.mkHom f.2 f.1) Z.swap
      μIso_hom_natural_right := fun Z f => μ_natural_right F Z.swap (Prod.mkHom f.2 f.1)
      associativity := fun X Y Z => Functor.LaxMonoidal.associativity F X.swap Y.swap Z.swap
      left_unitality := fun X => Functor.LaxMonoidal.left_unitality F X.swap
      right_unitality := fun X => Functor.LaxMonoidal.right_unitality F X.swap }

end Monoidal

variable {k : Type w} [Field k]

/-- The symmetry of the Deligne tensor product of finite tensor categories: if `T` presents `E` as
the Deligne tensor product `C ⊠ D`, by the functor `(c, d) ↦ c ⊠ d`, then `(d, c) ↦ c ⊠ d` presents
`E` as the Deligne tensor product `D ⊠ C`.

See more: dsps-dualizable-tensor-categories p.42 -/
def product {C D E : FinTensorCat.{w, v, u} k} (T : FinTensorCat.Product C D E) :
    FinTensorCat.Product D C E where
  functor := CategoryTheory.Prod.swap D.carrier C.carrier ⋙ T.functor
  monoidal := swapMonoidal T.functor
  isDeligneTensorProduct := T.isDeligneTensorProduct.flip

end Published2.DeligneSwap
