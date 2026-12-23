import Canon.Lemmas.Center.Biproduct
import Canon.Lemmas.TensorCat.LocalModule.Biproducts
import Canon.Lemmas.TensorCat.LocalModule.MonoidalLinear
import Canon.Published5.BosonAlgebra
import Canon.Published5.LocalModules.Centre

/-!
# The algebra of a local boson in the Drinfeld centre of the category of modules

Let `A` be a commutative algebra of the Drinfeld centre of a monoidal category `D`.  A local boson
is a local `A`-module `M` with `M ⊗_A M ≅ A` whose braiding with itself is the identity.  The
commutative algebra `A ⊕ M` of local modules becomes a commutative algebra of the Drinfeld centre of
the monoidal category of right modules over the algebra of `D` underlying `A`.

## Main definitions

* `Published5.centralBosonAlgebra F X ε h`: the algebra `𝟙 ⊕ X` of a boson along a central functor.
* `Published5.localBosonAlgebra M ε h`: the algebra `A ⊕ M` of a local boson.
-/

universe v v' u u'

open CategoryTheory MonoidalCategory BraidedCategory Limits TensorCat

namespace Published5

/-- The commutative algebra `𝟙 ⊕ X` of a boson `X` of a braided category `Z`, as a commutative
algebra of the Drinfeld centre of a monoidal category `B`, along a central functor from `Z` to
`B`. -/
noncomputable def centralBosonAlgebra {Z : Type u} [Category.{v} Z] [Preadditive Z]
    [MonoidalCategory Z] [MonoidalPreadditive Z] [HasBinaryBiproducts Z] [BraidedCategory Z]
    {B : Type u'} [Category.{v'} B] [MonoidalCategory B] (F : CentralFunctor Z B) (X : Z)
    (ε : X ⊗ X ≅ 𝟙_ Z) (h : (β_ X X).hom = 𝟙 (X ⊗ X)) : CommMon (Center B) :=
  letI := F.braided
  F.toCenter.mapCommMon.obj (bosonAlgebra X ε h)

variable {D : Type u} [Category.{v} D] [Preadditive D] [MonoidalCategory D] [MonoidalPreadditive D]
variable [HasFiniteBiproducts D] [HasCoequalizers D]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
variable [∀ X : DrinfeldCenter D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : DrinfeldCenter D, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- Local modules over an algebra of the Drinfeld centre have sums of two objects. -/
instance {A : DrinfeldCenter D} [MonObj A] : HasBinaryBiproducts (LocalMod A) :=
  have := CenterBiproduct.hasFiniteBiproducts (C := D)
  have := LocalMod.hasFiniteBiproducts A
  hasBinaryBiproducts_of_finite_biproducts _

/-- The regular algebra `A ⊕ M` of a local boson `M` over a commutative algebra `A` of the Drinfeld
centre `Z(D)`, as a commutative algebra of the Drinfeld centre of the monoidal category `Rep_D(A)`
of right modules over the algebra `F(A)` of `D` underlying `A`, which `CentralMod A` writes as
bimodules.

A local boson is a local `A`-module `M` with an isomorphism `ε : M ⊗_A M ≅ A` whose braiding with
itself is the identity.  The forgetful functor from the local modules to `Rep_D(A)` is a central
functor, `LocalModules.centre A`, and so lifts to a braided functor to the Drinfeld centre of
`Rep_D(A)`.  This functor is applied to the commutative algebra `A ⊕ M` of local modules.

See more: dno-structure-witt-group p.27
See more: dmno-witt-group-non p.16
Convention: the unit of the algebra is the inclusion of `A`, and `M` is multiplied with itself by `ε`, an argument. Setting: any monoidal category with a biadditive tensor product, finite sums and coequalizers preserved by tensoring, and any commutative algebra of its centre; the source takes a fusion category and a connected étale algebra. -/
noncomputable def localBosonAlgebra {A : DrinfeldCenter D} [MonObj A] [IsCommMonObj A]
    (M : LocalMod A) (ε : M ⊗ M ≅ 𝟙_ (LocalMod A)) (h : (β_ M M).hom = 𝟙 (M ⊗ M)) :
    CommMon (Center (CentralMod A)) :=
  centralBosonAlgebra (LocalModules.centre A) M ε h

end Published5
