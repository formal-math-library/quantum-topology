import Canon.TensorCat.DrinfeldCenter
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Induction from a monoidal category to its Drinfeld centre

The induction functor `I : C ⥤ Z(C)` of a monoidal category is the left adjoint of the functor
`F : Z(C) ⥤ C` that forgets the half-braiding. It exists for a fusion category; here its
existence is a hypothesis, Mathlib's class `Functor.IsRightAdjoint` for `F`.

## Main definitions

* `Published2.DrinfeldCenter.induction C`: the functor `I`.
* `Published2.DrinfeldCenter.inductionUnit C`: the unit `V ⟶ F(I(V))`.
* `Published2.DrinfeldCenter.inductionHomEquiv k V Y`: the linear isomorphism from the morphisms
  `I(V) ⟶ Y` of the centre to the morphisms `V ⟶ F(Y)` of `C`.
-/

universe w v u

noncomputable section

namespace Published2.DrinfeldCenter

open CategoryTheory MonoidalCategory TensorCat
open TensorCat.DrinfeldCenter (forget)

section

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [(forget C).IsRightAdjoint]

/-- The induction functor `I : C ⥤ Z(C)` of a monoidal category to its Drinfeld centre: the left
adjoint of the functor that forgets the half-braiding.

Convention: that the left adjoint exists is a hypothesis, which holds for a fusion category; two left adjoints are isomorphic by exactly one isomorphism compatible with their units, and Mathlib chooses one.

See more: kirillov-balsam-turaev-viro-extended-tqft p.7
See more: standard textbooks -/
def induction : C ⥤ DrinfeldCenter C :=
  (forget C).leftAdjoint

/-- The unit of the induction to the Drinfeld centre: the morphism `V ⟶ F(I(V))`, natural in `V`,
from an object of `C` to the underlying object of its induction.

Convention: it is the unit of the adjunction between induction and the forgetful functor.

See more: kirillov-balsam-turaev-viro-extended-tqft p.8 -/
def inductionUnit : 𝟭 C ⟶ induction C ⋙ forget C :=
  (Adjunction.ofIsRightAdjoint (forget C)).unit

end

section

variable (k : Type w) [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [(forget C).IsRightAdjoint]

/-- The adjunction isomorphism of the induction to the Drinfeld centre, for a `k`-linear monoidal
category `C`: the `k`-linear isomorphism from the morphisms `I(V) ⟶ Y` of the centre to the
morphisms `V ⟶ F(Y)` of `C`, which sends `f` to the unit `V ⟶ F(I(V))` followed by `F(f)`.

See more: kirillov-balsam-turaev-viro-extended-tqft p.7
See more: standard textbooks -/
def inductionHomEquiv (V : C) (Y : DrinfeldCenter C) :
    ((induction C).obj V ⟶ Y) ≃ₗ[k] (V ⟶ (forget C).obj Y) where
  toFun f := (inductionUnit C).app V ≫ (forget C).map f
  map_add' f g := by rw [DrinfeldCenter.forget_map_add, Preadditive.comp_add]
  map_smul' c f := by rw [DrinfeldCenter.forget_map_smul, Linear.comp_smul, RingHom.id_apply]
  invFun g := ((Adjunction.ofIsRightAdjoint (forget C)).homEquiv V Y).symm g
  left_inv f := ((Adjunction.ofIsRightAdjoint (forget C)).homEquiv V Y).left_inv f
  right_inv g := ((Adjunction.ofIsRightAdjoint (forget C)).homEquiv V Y).right_inv g

end

end Published2.DrinfeldCenter
