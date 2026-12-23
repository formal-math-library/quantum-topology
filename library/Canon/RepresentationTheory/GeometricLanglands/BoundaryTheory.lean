/-
Factorization objects of a unital factorization algebra on a set of points.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricWhiskering
import Canon.RepresentationTheory.GeometricLanglands.BoundaryTheory.FactorizationAlgebra

/-!
# Factorization objects

Let `Z` be a unital factorization algebra on a set `P` of points. A factorization algebra object
`Θ` of `Z` has a value `Θ_I : 1 → Z_I` for every finite set `I ⊆ P`, isomorphisms
`Θ_I ⊠ Θ_J ≅ Θ_{I ∪ J}` for disjoint `I`, `J`, and a morphism from the unit of `Z` to `Θ`. All its
coherences are those of a symmetric monoidal transformation.

## Main definitions

* `CategoryTheory.Bicategory.UnitalFactorizationAlgebra.FactorizationObject`: a unital
  factorization algebra object of `Z`.
* `CategoryTheory.Bicategory.UnitalFactorizationAlgebra.unit`: the unit `Z(D)` of `Z`.
-/

universe w v u u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.UnitalFactorizationAlgebra

open ComplementaryLemmas LocallyDiscrete

variable {C : SymMonBicat.{w, v, u}} {P : Type u₁} (Z : UnitalFactorizationAlgebra C P)

/-- The values of `Z` at finite families and exact maps. -/
abbrev exactValues :
    SymmetricMonoidalHomomorphism (symMonBicat (WideSubcategory (FinsetFamily.exact P))) C :=
  (symmetricMonoidalHomomorphism (wideSubcategoryInclusion (FinsetFamily.exact P))).comp
    Z.toHomomorphism

/-- The value `Z_() ≃ 1` of `Z` at the empty family, as a constant on finite families. -/
abbrev emptyValue :
    SymmetricMonoidalHomomorphism (symMonBicat (WideSubcategory (FinsetFamily.exact P))) C :=
  (symmetricMonoidalHomomorphism (FinsetFamily.constEmpty P)).comp Z.toHomomorphism

/-- The unit `Z(D)` of `Z`: at the family `F` it is the insertion of units `Z_() → Z_F`, where
`Z_() ≃ 1` is the value at the empty family. -/
def unit : SymmetricMonoidalTransformation Z.emptyValue Z.exactValues :=
  (symmetricMonoidalTransformation (FinsetFamily.fromEmpty P)).postWhisker Z.toHomomorphism

/-- A *unital factorization algebra object* `Θ` of `Z`: a section `Θ_I : 1 → Z_I` of `Z`,
compatible with factorization, and a unit morphism `Φ : Z(D) → Θ`. In detail, the section is a
symmetric monoidal transformation on finite families and exact maps, from the constant `Z_() ≃ 1`
to `Z`. Its tensor constraint and its naturality at the maps `(I, J) → (I ∪ J)` for disjoint
`I`, `J` give the isomorphisms `Θ_I ⊠ Θ_J ≅ Θ_{I ∪ J}`, which are associative, unital and
symmetric by the axioms of such a transformation; `Φ` is a modification of these
transformations, so it is compatible with factorization.

See more: ben-zvi-sakellaridis-venkatesh-relative p.440
Convention: as in `UnitalFactorizationAlgebra`, only finite sets of distinct points are considered. -/
structure FactorizationObject where
  /-- The section `Θ`. -/
  toTransformation : SymmetricMonoidalTransformation Z.emptyValue Z.exactValues
  /-- The unit morphism `Φ : Z(D) → Θ`. -/
  fromUnit : Z.unit.Modification toTransformation

/-- The value `Z(D)_F : 1 → Z_F` of the unit. -/
def vacuum (F : FinsetFamily P) : C.monoidal.tensorUnit.unit ⟶ Z.values.obj ⟨F⟩ :=
  Z.toHomomorphism.ι.hom ≫ Z.unit.app ⟨⟨F⟩⟩

namespace FactorizationObject

variable {Z} (Θ : Z.FactorizationObject)

/-- The maps `Z_() → Z_F` of `Θ`, natural in exact maps of the families. -/
def values : Z.emptyValue.toPseudofunctor ⟶ Z.exactValues.toPseudofunctor :=
  Θ.toTransformation.toStrongTrans

/-- The isomorphisms that join the values of `Θ` at two families to the value at both together. -/
def join (F G : LocallyDiscrete (WideSubcategory (FinsetFamily.exact P))) :
    TensorComparison.TensorModCell Z.emptyValue.χ.hom Z.exactValues.χ.hom Θ.values F G :=
  Θ.toTransformation.tensorMod F G

/-- The value `Θ_F : 1 → Z_F`. -/
def app (F : FinsetFamily P) : C.monoidal.tensorUnit.unit ⟶ Z.values.obj ⟨F⟩ :=
  Z.toHomomorphism.ι.hom ≫ Θ.values.app ⟨⟨F⟩⟩

/-- The value `Φ_F : Z(D)_F → Θ_F` of the unit morphism. -/
def unitMap (F : FinsetFamily P) : Z.vacuum F ⟶ Θ.app F :=
  Z.toHomomorphism.ι.hom ◁ Θ.fromUnit.app ⟨⟨F⟩⟩

end FactorizationObject

end CategoryTheory.Bicategory.UnitalFactorizationAlgebra
