/-
Objects of the Drinfeld centre act on a module category by central module functors.
-/
import Canon.Lemmas.TensorCat.DoubleCentralizer.CenterFunctor
import Canon.TensorCat.DrinfeldCenter

/-!
# The action of the Drinfeld centre on a module category

Let `C` be a `k`-linear monoidal category acting on a `k`-linear category `M`. For an object `Z` of
the Drinfeld centre of `C` the functor `Z ⊙ₗ - : M ⥤ M` is a `C`-module functor, by the
half-braiding of `Z`. Every module functor `U : M ⥤ M` commutes with it, by the module structure
`Z ⊙ₗ U m ≅ U (Z ⊙ₗ m)` of `U`. So `Z ⊙ₗ -` is a module functor over `C` and over the dual category
`TensorCat.ModuleEnd k C M` at once, and an object of the Drinfeld centre of the dual category.

* `Published.TensorCategory.centralAction k M Z`: the functor `Z ⊙ₗ -` with both structures.
-/

noncomputable section

namespace Published.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction TensorCat
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

universe w v₁ u₁ v₂ u₂

variable (k : Type w) [Ring k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M] [∀ X : C, PreservesFiniteColimits (actionLeft M X)]

/-- The *action of a central object* `Z` on a module category `M`: the functor `Z ⊙ₗ - : M ⥤ M` with
its structure of a module functor over `C ⊠ C*_M`, where `C*_M` is the dual category of the module
functors `U : M ⥤ M`. It consists of

* the isomorphisms `c ⊙ₗ Z ⊙ₗ m ≅ (c ⊗ Z) ⊙ₗ m ≅ (Z ⊗ c) ⊙ₗ m ≅ Z ⊙ₗ c ⊙ₗ m` for the objects `c` of
  `C`, which the half-braiding of `Z` gives;
* the isomorphisms `Z ⊙ₗ U m ≅ U (Z ⊙ₗ m)` for the objects `U` of `C*_M`, which the module structure
  of `U` gives. They are isomorphisms of module functors, natural and multiplicative in `U`, and so
  they are a half-braiding.

See more: egno-tensor-categories p.184
Convention: a module functor over `C ⊠ C*_M` is given as an object of the centre of `C*_M`; half-braidings are `Z ⊗ c ≅ c ⊗ Z`, the inverses of the source's `c ⊗ Z ≅ Z ⊗ c`; `C` is any linear monoidal category and `M` any linear module category on which its objects act by right exact functors. -/
def centralAction (Z : DrinfeldCenter C) : DrinfeldCenter (ModuleEnd k C M) :=
  DrinfeldCenter.mk
    { toFunctor := actionLeft M ((DrinfeldCenter.forget C).obj Z)
      additive := (centerObj k M Z).additive
      linear := (centerObj k M Z).linear
      preservesFiniteColimits := inferInstance
      leftLinear :=
        { centerLeftLinear M Z with
          μₗ c m := (αₗ c _ m).inv ≫ (DrinfeldCenter.halfBraiding Z c).inv ⊵ₗ m ≫ (αₗ _ c m).hom
          δₗ c m := (αₗ _ c m).inv ≫ (DrinfeldCenter.halfBraiding Z c).hom ⊵ₗ m ≫ (αₗ c _ m).hom } }
    { β U := ModuleEnd.isoMk (NatIso.ofComponents
          (fun m => μₗIso U.toFunctor ((DrinfeldCenter.forget C).obj Z) m)
          (fun {m m'} f => μₗ_naturality_right U.toFunctor ((DrinfeldCenter.forget C).obj Z) f))
          (fun c m => (DoubleCentralizer.swapIso k Z U).inv.2 c m)
      monoidal U U' := ModuleEnd.hom_ext fun m => by
        change μₗ U.toFunctor ((DrinfeldCenter.forget C).obj Z) (U'.toFunctor.obj m) ≫
            U.toFunctor.map (μₗ U'.toFunctor ((DrinfeldCenter.forget C).obj Z) m) =
          𝟙 _ ≫ μₗ U.toFunctor ((DrinfeldCenter.forget C).obj Z) (U'.toFunctor.obj m) ≫ 𝟙 _ ≫
            U.toFunctor.map (μₗ U'.toFunctor ((DrinfeldCenter.forget C).obj Z) m) ≫ 𝟙 _
        simp
      naturality f := ModuleEnd.hom_ext fun m =>
        ModuleEnd.natTrans_μₗ f ((DrinfeldCenter.forget C).obj Z) m }

end Published.TensorCategory
