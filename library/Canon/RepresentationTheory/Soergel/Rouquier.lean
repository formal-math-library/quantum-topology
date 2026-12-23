import Canon.Algebra.Homology.HomotopyCategory.Additive
import Canon.RepresentationTheory.Soergel.Classical.Duality
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.Monoidal

universe u v

open CategoryTheory MonoidalCategory Limits

namespace HomotopyCategory.Bounded

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- The monoidal structure on `K^b(C)` induced from that of `C`: the product `FG` of two bounded
complexes is (the class of) the total complex of their tensor product, `(FG)^n = ⨁_{i+j=n} F^i ⊗
G^j` with Mathlib's signs (`HomologicalComplex.tensorObj`, defined whenever these sums exist),
naturally in chain maps, and the unit is `𝟙` in degree `0`. The associator and the unitors are
the classes of Mathlib's chain-level ones (`HomologicalComplex.associator`, `leftUnitor`,
`rightUnitor`), transported along `tensorObjIso` and chain-level lifts of `tensorObjIso` and
`tensorUnitIso`, wherever those exist.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §6.4, unnumbered.
Catalogue: rt-con-monoidal-structure-k-b-induced-b. -/
structure InducedMonoidal where
  /-- The monoidal structure on `K^b(C)`, the product written `FG`. -/
  [monoidal : MonoidalCategory (HomotopyCategory.Bounded C)]
  /-- `FG` is the total complex of `F ⊗ G`. -/
  tensorObjIso (K L : HomotopyCategory.Bounded C) [HomologicalComplex.HasTensor K.obj.as L.obj.as] :
    (K ⊗ L).obj ≅ (HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj
      (HomologicalComplex.tensorObj K.obj.as L.obj.as)
  /-- The identification `FG ≅ Tot(F ⊗ G)` is natural in chain maps. -/
  tensorObjIso_natural {K K' L L' : HomotopyCategory.Bounded C}
      [HomologicalComplex.HasTensor K.obj.as L.obj.as]
      [HomologicalComplex.HasTensor K'.obj.as L'.obj.as]
      (f : K.obj.as ⟶ K'.obj.as) (g : L.obj.as ⟶ L'.obj.as) :
    (ObjectProperty.homMk (X := K) (Y := K')
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map f) ⊗ₘ
      ObjectProperty.homMk (X := L) (Y := L')
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map g)).hom ≫
        (tensorObjIso K' L').hom =
      (tensorObjIso K L).hom ≫
        (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map (HomologicalComplex.tensorHom f g)
  /-- The unit is `𝟙` in degree `0`. -/
  tensorUnitIso : (𝟙_ (HomotopyCategory.Bounded C)).obj ≅
    (HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj
      (HomologicalComplex.tensorUnit C (ComplexShape.up ℤ))
  /-- The left unitor `𝟙F ≅ F` is the class of the chain-level left unitor, transported along
  `tensorObjIso` and a chain-level lift `u` of `tensorUnitIso`. -/
  leftUnitor_hom_hom
      [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
      (K : HomotopyCategory.Bounded C)
      [HomologicalComplex.HasTensor (𝟙_ (HomotopyCategory.Bounded C)).obj.as K.obj.as]
      (u : (𝟙_ (HomotopyCategory.Bounded C)).obj.as ⟶
        HomologicalComplex.tensorUnit C (ComplexShape.up ℤ))
      (hu : (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map u = tensorUnitIso.hom) :
    (λ_ K).hom.hom = (tensorObjIso _ K).hom ≫
      (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
        (HomologicalComplex.tensorHom u (𝟙 K.obj.as) ≫
          (HomologicalComplex.leftUnitor K.obj.as).hom)
  /-- The right unitor `F𝟙 ≅ F` is the class of the chain-level right unitor, transported along
  `tensorObjIso` and a chain-level lift `u` of `tensorUnitIso`. -/
  rightUnitor_hom_hom
      [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
      (K : HomotopyCategory.Bounded C)
      [HomologicalComplex.HasTensor K.obj.as (𝟙_ (HomotopyCategory.Bounded C)).obj.as]
      (u : (𝟙_ (HomotopyCategory.Bounded C)).obj.as ⟶
        HomologicalComplex.tensorUnit C (ComplexShape.up ℤ))
      (hu : (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map u = tensorUnitIso.hom) :
    (ρ_ K).hom.hom = (tensorObjIso K _).hom ≫
      (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
        (HomologicalComplex.tensorHom (𝟙 K.obj.as) u ≫
          (HomologicalComplex.rightUnitor K.obj.as).hom)
  /-- The associator `(FG)H ≅ F(GH)` is the class of the chain-level associator, transported
  along `tensorObjIso` and chain-level lifts `a`, `b` of `tensorObjIso` for `FG` and `GH`. -/
  associator_hom_hom (K L M : HomotopyCategory.Bounded C)
      [HomologicalComplex.HasTensor K.obj.as L.obj.as]
      [HomologicalComplex.HasTensor L.obj.as M.obj.as]
      [HomologicalComplex.HasTensor (K ⊗ L).obj.as M.obj.as]
      [HomologicalComplex.HasTensor K.obj.as (L ⊗ M).obj.as]
      [HomologicalComplex.HasTensor (HomologicalComplex.tensorObj K.obj.as L.obj.as) M.obj.as]
      [HomologicalComplex.HasTensor K.obj.as (HomologicalComplex.tensorObj L.obj.as M.obj.as)]
      [HomologicalComplex.HasGoodTensor₁₂ K.obj.as L.obj.as M.obj.as]
      [HomologicalComplex.HasGoodTensor₂₃ K.obj.as L.obj.as M.obj.as]
      (a : (K ⊗ L).obj.as ⟶ HomologicalComplex.tensorObj K.obj.as L.obj.as)
      (ha : (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map a = (tensorObjIso K L).hom)
      (b : (L ⊗ M).obj.as ⟶ HomologicalComplex.tensorObj L.obj.as M.obj.as)
      (hb : (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map b = (tensorObjIso L M).hom) :
    (α_ K L M).hom.hom ≫ (tensorObjIso K (L ⊗ M)).hom ≫
        (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
          (HomologicalComplex.tensorHom (𝟙 K.obj.as) b) =
      (tensorObjIso (K ⊗ L) M).hom ≫ (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
        (HomologicalComplex.tensorHom a (𝟙 M.obj.as) ≫
          (HomologicalComplex.associator K.obj.as L.obj.as M.obj.as).hom)

end HomotopyCategory.Bounded
