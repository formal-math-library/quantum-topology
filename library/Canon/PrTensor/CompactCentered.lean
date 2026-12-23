/-
The 2-category of centered bimodule categories and compact-preserving centered bimodule
functors between two central algebras.
-/
import Canon.PrTensor.Centered
import Canon.PrTensor.IndCompletion
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# The 2-category `Hom(C, D)` of centered bimodules and compact-preserving functors

For `A`–`B`-central algebras `C` and `D`, Brochier, Jordan and Snyder write `Hom(C, D)` for
the 2-category of `A`–`B`-centered `C`–`D`-bimodule categories, centered bimodule functors
that preserve compact objects, and bimodule transformations. It is the sub-bicategory of
`PrTensor.CenteredBimod.bicategory`, which has all centered bimodule functors, on the
1-morphisms that preserve compact objects, with all 2-morphisms between them.

* `PrTensor.CompactCenteredBimod C D`: the type of objects, a synonym of the type of centered
  bimodule categories.
* `PrTensor.CompactCenteredBimod.bicategory`: the 2-category `Hom(C, D)`.
-/

namespace PrTensor

open CategoryTheory Bicategory

universe u

variable {k : Type u} [Field k] {A B : BrTensCat k}

/-- The type of objects of the 2-category `Hom(C, D)`: a synonym of the type of centered
bimodule categories between the `A`–`B`-central algebras `C` and `D`, which carries the
bicategory structure whose 1-morphisms preserve compact objects. -/
def CompactCenteredBimod (C D : CentralAlg A B) :=
  CenteredBimod C D

namespace CompactCenteredBimod

variable {C D : CentralAlg A B}

/-- A centered bimodule category as an object of `Hom(C, D)`. -/
def of (M : CenteredBimod C D) : CompactCenteredBimod C D :=
  M

/-- The centered bimodule category that an object of `Hom(C, D)` is. -/
def as (M : CompactCenteredBimod C D) : CenteredBimod C D :=
  M

/-- The centered bimodule functors from `M` to `N` that preserve compact objects. -/
def preservesCompact (M N : CompactCenteredBimod C D) : ObjectProperty (M.as ⟶ N.as) :=
  fun F => PreservesCompactObjects F.toHom.toBimoduleFunctor.toFunctor

/-- The 2-category `Hom(C, D)` of `A`–`B`-centered `C`–`D`-bimodule categories, for
`A`–`B`-central algebras `C` and `D` over braided tensor categories `A` and `B` in the
presentable setting. Its objects are the centered bimodule categories between `C` and `D`:
the `C`–`D`-bimodule categories with a centered structure for `A ⊠ Bᵇᵒᵖ`, acting through the
central structures of `C` and `D`. Its 1-morphisms are the centered bimodule functors that
preserve compact objects, composed as functors. Its 2-morphisms are all the bimodule
transformations between these functors. Whiskerings, associators and unitors are those of
the bicategory of all centered bimodule functors.

The source takes `A` and `B` braided fusion categories over a field of characteristic zero
and `C`, `D` fusion; here `A` and `B` are any braided tensor categories and `C`, `D` any
central algebras, over any field.

Convention: a 2-category is given as a bicategory, in which functors compose strictly and the associators and unitors have identity components; compact objects are the finitely presentable objects.

See more: brochier-jordan-snyder-dualizability p.61
See more: brochier-jordan-snyder-dualizability p.40
See more: brochier-jordan-snyder-dualizability p.61
See more: brochier-jordan-snyder-dualizability p.40 -/
instance bicategory : Bicategory (CompactCenteredBimod C D) where
  Hom M N := (preservesCompact M N).FullSubcategory
  id M := ⟨𝟙 M.as, fun _ h => h⟩
  comp F G := ⟨F.obj ≫ G.obj, fun X h => G.property _ (F.property X h)⟩
  homCategory M N := inferInstanceAs (Category (preservesCompact M N).FullSubcategory)
  whiskerLeft {M _ P} F {G H} η :=
    (ObjectProperty.homMk (F.obj ◁ η.hom) : (⟨F.obj ≫ G.obj, _⟩ :
      (preservesCompact M P).FullSubcategory) ⟶ ⟨F.obj ≫ H.obj, _⟩)
  whiskerRight {M _ P} {F G} η H :=
    (ObjectProperty.homMk (η.hom ▷ H.obj) : (⟨F.obj ≫ H.obj, _⟩ :
      (preservesCompact M P).FullSubcategory) ⟶ ⟨G.obj ≫ H.obj, _⟩)
  associator {M _ _ Q} F G H :=
    (ObjectProperty.isoMk _ (α_ F.obj G.obj H.obj) : (⟨(F.obj ≫ G.obj) ≫ H.obj, _⟩ :
      (preservesCompact M Q).FullSubcategory) ≅ ⟨F.obj ≫ G.obj ≫ H.obj, _⟩)
  leftUnitor {M N} F :=
    (ObjectProperty.isoMk _ (λ_ F.obj) : (⟨𝟙 M.as ≫ F.obj, _⟩ :
      (preservesCompact M N).FullSubcategory) ≅ F)
  rightUnitor {M N} F :=
    (ObjectProperty.isoMk _ (ρ_ F.obj) : (⟨F.obj ≫ 𝟙 N.as, _⟩ :
      (preservesCompact M N).FullSubcategory) ≅ F)
  whiskerLeft_id F G := ObjectProperty.hom_ext _ (Bicategory.whiskerLeft_id F.obj G.obj)
  whiskerLeft_comp F _ _ _ η θ :=
    ObjectProperty.hom_ext _ (Bicategory.whiskerLeft_comp F.obj η.hom θ.hom)
  id_whiskerLeft η := ObjectProperty.hom_ext _ (Bicategory.id_whiskerLeft η.hom)
  comp_whiskerLeft F G _ _ η :=
    ObjectProperty.hom_ext _ (Bicategory.comp_whiskerLeft F.obj G.obj η.hom)
  id_whiskerRight F G := ObjectProperty.hom_ext _ (Bicategory.id_whiskerRight F.obj G.obj)
  comp_whiskerRight η θ F :=
    ObjectProperty.hom_ext _ (Bicategory.comp_whiskerRight η.hom θ.hom F.obj)
  whiskerRight_id η := ObjectProperty.hom_ext _ (Bicategory.whiskerRight_id η.hom)
  whiskerRight_comp η G H :=
    ObjectProperty.hom_ext _ (Bicategory.whiskerRight_comp η.hom G.obj H.obj)
  whisker_assoc F _ _ η H :=
    ObjectProperty.hom_ext _ (Bicategory.whisker_assoc F.obj η.hom H.obj)
  whisker_exchange η θ := ObjectProperty.hom_ext _ (Bicategory.whisker_exchange η.hom θ.hom)
  pentagon F G H K := ObjectProperty.hom_ext _ (Bicategory.pentagon F.obj G.obj H.obj K.obj)
  triangle F G := ObjectProperty.hom_ext _ (Bicategory.triangle F.obj G.obj)

end CompactCenteredBimod

end PrTensor
