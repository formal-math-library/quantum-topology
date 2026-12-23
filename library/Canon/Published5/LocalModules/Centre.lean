/-
Local modules as objects of the Drinfeld centre of the category of modules.
-/
import Canon.CategoryTheory.Monoidal.CentralFunctor
import Canon.Lemmas.Published5.LocalCentre

/-!
# Local modules in the Drinfeld centre of the category of modules

Let `A` be a commutative algebra of the Drinfeld centre `Z(D)` of a monoidal category `D`.  A local
`A`-module `M` of `Z(D)` has an underlying right module `F(M)` in `D`.  The half-braiding of `M`
descends to isomorphisms `F(M) ⊗_A V ≅ V ⊗_A F(M)` for all right modules `V`, so that `F(M)` becomes
an object of the Drinfeld centre of the monoidal category of right modules.

## Main definition

* `Published5.LocalModules.centre A`: the braided functor that sends `M` to this object.
-/

universe v u

open CategoryTheory MonoidalCategory Limits TensorCat

namespace Published5.LocalModules

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [HasCoequalizers D]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
variable [∀ X : DrinfeldCenter D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : DrinfeldCenter D, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The forgetful functor from the local `A`-modules of the Drinfeld centre `Z(D)` to the category
`Rep_D(A)` of right modules over the underlying algebra `F(A)` of `D`, as a central functor: the
braided monoidal functor from local modules to the Drinfeld centre of `Rep_D(A)` that sends `M` to
its underlying right module `F(M)`, with the half-braiding `F(M) ⊗_A V ≅ V ⊗_A F(M)` that the
half-braiding `F(M) ⊗ V ≅ V ⊗ F(M)` of `M` induces.

See more: dmno-witt-group-non p.16
See more: dmno-witt-group-non p.18
Convention: half-braidings go from `X ⊗ V` to `V ⊗ X`, as in Mathlib, in both centres; with the source's direction both braidings are reversed and the functor is braided all the same. Setting: any monoidal category with coequalizers, preserved by tensoring as are those of its centre, and any commutative algebra of the centre; the source takes a fusion category and a connected étale algebra. -/
noncomputable def centre (A : DrinfeldCenter D) [MonObj A] [IsCommMonObj A] :
    BraidedCategory.CentralFunctor (LocalMod A) (CentralMod A) where
  toCenter := CentralMod.localCentre A

end Published5.LocalModules
