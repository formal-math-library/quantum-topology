/-
Modules over commutative semisimple algebras as finite tensor categories, and modules over an
algebra over two of them as a finite bimodule category.
-/
import Canon.Lemmas.Links2.ScalarAction.RightExact
import Canon.Lemmas.TensorCat.CommModules.Rigid
import Canon.Lemmas.TensorCat.FiniteModules.Semisimple
import Canon.TensorCat.TC.Cells

/-!
# Modules over commutative semisimple algebras as finite tensor categories

Let `k` be a field.

* `Published2.ScalarAction.finTensorCat k S`: the modules over a commutative semisimple algebra
  `S`, with the tensor product over `S`, as a finite tensor category.
* `Published2.ScalarAction.finBimodCat k S T A`: the modules over an algebra `A` over two such
  algebras `S` and `T` as a finite bimodule category between their finite tensor categories.
-/

namespace Published2.ScalarAction

open CategoryTheory TensorCat

universe w

private instance (k S : Type w) [Field k] [CommRing S] [Algebra k S] :
    MonoidalLinear k (FGModuleCat.{w} S) where
  whiskerLeft_smul X _ _ r f := MonoidalLinear.whiskerLeft_smul X (algebraMap k S r) f
  smul_whiskerRight r _ _ f X := MonoidalLinear.smul_whiskerRight (algebraMap k S r) f X

/-- The finitely generated modules over a commutative semisimple algebra `S` of finite dimension
over a field `k`, with the tensor product over `S`, as a finite tensor category over `k`. Its unit
object is `S`, which is simple only if `S` is a field.

See more: standard notion (the tensor category of modules over a commutative semisimple algebra)
Convention: `S` is semisimple because otherwise not every module has a dual. -/
noncomputable def finTensorCat (k S : Type w) [Field k] [CommRing S] [Algebra k S]
    [Module.Finite k S] [IsSemisimpleRing S] : FinTensorCat.{w, w, w + 1} k where
  carrier := FGModuleCat.{w} S
  isFiniteAbelian := FiniteModules.isFiniteAbelian k S
  tensor_bilinear :=
    isRightExactBilinear_curriedTensor_of_rigid k _ (CommModules.nonempty_rigidCategory S)
  rigid := CommModules.nonempty_rigidCategory S

/-- The finitely generated modules over an algebra `A` of finite dimension over a field `k` that is
an algebra over two commutative semisimple algebras `S` and `T`, as a finite bimodule category: the
`S`-modules act from the left and the `T`-modules from the right, by the tensor products over `S`
and over `T`.

See more: standard notion (bimodule category of the modules over an algebra over two commutative algebras) -/
noncomputable def finBimodCat (k S T A : Type w) [Field k] [CommRing S] [Algebra k S]
    [Module.Finite k S] [IsSemisimpleRing S] [CommRing T] [Algebra k T] [Module.Finite k T]
    [IsSemisimpleRing T] [Ring A] [Algebra k A] [Module.Finite k A] [Algebra S A]
    [IsScalarTower k S A] [Algebra T A] [IsScalarTower k T A] :
    FinBimodCat k (finTensorCat k S) (finTensorCat k T) where
  carrier := FGModuleCat.{w} A
  leftAction := leftAction S A
  rightAction :=
    letI := leftAction T A
    braidedRightAction (FGModuleCat.{w} T) (FGModuleCat.{w} A)
  bimodule := bimoduleCategory S T A
  isFiniteAbelian := FiniteModules.isFiniteAbelian k A
  leftAction_bilinear := isRightExactBilinear_leftAction k S A
  rightAction_bilinear := isRightExactBilinear_braidedRightAction k T A

end Published2.ScalarAction
