/-
The module functor between categories of right modules given by a bimodule.
-/
import Canon.TensorCat.FRS.MoritaEquivalence
import Canon.TensorCat.RightModule.LeftAction
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Tensoring right modules with a bimodule

An `F`–`G`-bimodule `X` sends right `F`-modules to right `G`-modules by `N ↦ N ⊗_F X`, and this
is a module functor for the action of the ambient category from the left.

* `TensorCat.RightMod.TensorFunctor P`: a functor with this universal property.
-/

universe v u

namespace TensorCat.RightMod

open CategoryTheory MonoidalCategory Limits MonoidalLeftAction Functor.OplaxLeftLinear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {F G X : C} [MonObj F] [MonObj G]

/-- A presentation of the module functor `- ⊗_F X` from right `F`-modules to right `G`-modules
of an `F`–`G`-bimodule `X`: natural maps `N ⊗ X ⟶ N ⊗_F X` that are coequalisers of the two
actions of `F`, are linear for the right action of `G`, and commute with the action from the left.

See more: kmrs-domain-walls-between p.21
Convention: the relative tensor product is given by its universal property, as `BimoduleStructure.IsTensorOver` gives it for bimodules. -/
structure TensorFunctor (P : BimoduleStructure F G X) where
  /-- The functor `N ↦ N ⊗_F X`. -/
  functor : RightMod F ⥤ RightMod G
  /-- Its module structure. -/
  [leftLinear : functor.LeftLinear C]
  /-- The projections `N ⊗ X ⟶ N ⊗_F X`. -/
  proj (N : RightMod F) : N.X ⊗ X ⟶ (functor.obj N).X
  proj_natural {N N' : RightMod F} (f : N ⟶ N') :
    f.1 ▷ X ≫ proj N' = proj N ≫ (functor.map f).1
  condition (N : RightMod F) :
    N.act ▷ X ≫ proj N = ((α_ N.X F X).hom ≫ N.X ◁ P.actLeft) ≫ proj N
  isCoequalizer (N : RightMod F) : Nonempty (IsColimit (Cofork.ofπ (proj N) (condition N)))
  proj_act (N : RightMod F) :
    proj N ▷ G ≫ (functor.obj N).act = (α_ N.X X G).hom ≫ N.X ◁ P.actRight ≫ proj N
  proj_lineator (c : C) (N : RightMod F) :
    proj (c ⊙ₗ N) ≫ (δₗ functor c N).1 = (α_ c N.X X).hom ≫ c ◁ proj N

/-- The functor of a presentation is a module functor. -/
instance TensorFunctor.instLeftLinear {P : BimoduleStructure F G X} (T : TensorFunctor P) :
    T.functor.LeftLinear C :=
  T.leftLinear

end TensorCat.RightMod
