import Canon.CategoryTheory.Monoidal.Frobenius
import Canon.Frobenius.Basic
import Canon.Lemmas.Frobenius.ModuleCatObject

/-!
# Frobenius algebras as Frobenius objects of the category of modules

A Frobenius algebra over a commutative ring `k` is an algebra with a coalgebra structure subject
to the Frobenius law.  Its four structure maps are morphisms of the monoidal category of
`k`-modules, and its laws are those of a Frobenius object of this category.

## Main definition

* `Published3.FrobeniusAlgebra.toFrobeniusObj k A`: the Frobenius object of `k`-modules which a
  Frobenius algebra `A` gives.
-/

open CategoryTheory

universe u

namespace Published3

/-- The **Frobenius object of a Frobenius algebra** `A` over the commutative ring `k`: the
`k`-module `A` as an object of the monoidal category of `k`-modules, with the multiplication
`A ⊗ A ⟶ A` and the unit `k ⟶ A` of the algebra and the comultiplication `A ⟶ A ⊗ A` and the
counit `A ⟶ k` of the coalgebra.

See more: kock-frobenius-algebras-2d-tqft-notes p.44 -/
noncomputable abbrev FrobeniusAlgebra.toFrobeniusObj (k A : Type u) [CommRing k] [Ring A]
    [Algebra k A] [Coalgebra k A] [FrobeniusAlgebra k A] : FrobeniusObj (ModuleCat.of k A) where
  mul := ModuleCat.ofHom (LinearMap.mul' k A)
  one := ModuleCat.ofHom (Algebra.linearMap k A)
  comul := ModuleCat.ofHom Coalgebra.comul
  counit := ModuleCat.ofHom Coalgebra.counit
  one_mul := (ModuleCat.monObjOfAlgebra k A).one_mul
  mul_one := (ModuleCat.monObjOfAlgebra k A).mul_one
  mul_assoc := (ModuleCat.monObjOfAlgebra k A).mul_assoc
  counit_comul := (ModuleCat.comonObjOfCoalgebra k A).counit_comul
  comul_counit := (ModuleCat.comonObjOfCoalgebra k A).comul_counit
  comul_assoc := (ModuleCat.comonObjOfCoalgebra k A).comul_assoc
  mul_comul := ModuleCat.mul_comul_of_frobeniusAlgebra
  mul_comul' := ModuleCat.mul_comul'_of_frobeniusAlgebra

end Published3
