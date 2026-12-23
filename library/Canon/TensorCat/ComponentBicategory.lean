import Canon.Lemmas.TensorCat.Component
import Canon.Lemmas.TensorCat.RetractWhisker
import Canon.Lemmas.TensorCat.UnitImage
import Canon.RepresentationTheory.Modular.GAlgebra
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The bicategory of a multitensor category

Let `C` be a multitensor category over an algebraically closed field `k`. The primitive
idempotents `pᵢ`, `i ∈ I`, of the algebra of endomorphisms of the unit object `𝟙` cut the unit
object into their images `𝟙ᵢ`, and `C` into the component subcategories `Cᵢⱼ = 𝟙ᵢ ⊗ C ⊗ 𝟙ⱼ`.
These are the hom-categories of a bicategory with set of objects `I`: a 1-morphism from `j` to
`i` is an object of `Cᵢⱼ`, the 2-morphisms are the morphisms of `C`, composition is the tensor
product, and the identity of `i` is `𝟙ᵢ`.

* `TensorCat.PrimitiveUnitIdempotent k C`: the set `I` of primitive idempotents of `End(𝟙)`.
* `TensorCat.unitSummand k C p`: the summand `𝟙ₚ` of the unit object, the image of `p`, and
  `TensorCat.unitSummandRetract k C p`: its inclusion into the unit object and the projection
  of the unit object onto it.
* `TensorCat.multitensorBicategory k C`: the bicategory structure on
  `PrimitiveUnitIdempotent k C`.
* `TensorCat.PrimitiveUnitIdempotent.homObj`, `TensorCat.PrimitiveUnitIdempotent.homMap`: the
  object of `C` underlying a 1-morphism and the morphism of `C` underlying a 2-morphism.

The construction uses only that the `𝟙ᵢ` are direct summands of the unit object, and is made
for any family of direct summands of the unit object of a monoidal category:

* `TensorCat.ComponentIndex R`: the objects, the indices of the family of summands `R`;
  `TensorCat.ComponentIndex.of R i` is the object of index `i`.
* `TensorCat.retractBicategory R`: the bicategory structure.
* `TensorCat.ComponentIndex.homObj`, `TensorCat.ComponentIndex.homMap`: the object of `C`
  underlying a 1-morphism and the morphism of `C` underlying a 2-morphism.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {I : Type w} {U : I → C}

/-- The objects of the bicategory of components of a monoidal category `C`, for a family `R`
of direct summands `U i` of the unit object: the indices `i` of the family, as a copy of the
index type that remembers the family. -/
@[nolint unusedArguments]
def ComponentIndex (_R : ∀ i, Retract (U i) (𝟙_ C)) : Type w :=
  I

/-- The object of the bicategory of components given by the index `i`. -/
def ComponentIndex.of (R : ∀ i, Retract (U i) (𝟙_ C)) (i : I) : ComponentIndex R :=
  i

/-- The bicategory of components of a monoidal category `C`, for a family `R` of direct
summands `U i` of the unit object, given as retracts with inclusions `(R i).i : U i ⟶ 𝟙_ C`,
retractions `(R i).r` and idempotents `p i = (R i).r ≫ (R i).i`.

Its objects are the indices. The category of 1-morphisms from `j` to `i` is the component
`C_ij`, the full subcategory `componentSubcategory (p i) (p j)` of `C`; so a 2-morphism is a
morphism of `C`, with the composition and the identities of `C`. The composite of `Y : l ⟶ j`
and `X : j ⟶ i` is `X ⊗ Y`, and on 2-morphisms the composition is the tensor product of
morphisms. The identity 1-morphism of `i` is `U i`. The associator is the associativity
constraint of `C`, and the unitors `X ⊗ U j ≅ X` and `U i ⊗ X ≅ X` are the unit constraints of
`C` composed with the inclusions of `U j` and `U i` into the unit object. -/
instance retractBicategory (R : ∀ i, Retract (U i) (𝟙_ C)) : Bicategory (ComponentIndex R) where
  Hom j i := (componentSubcategory ((R i).r ≫ (R i).i) ((R j).r ≫ (R j).i)).FullSubcategory
  homCategory _ _ := inferInstance
  id i := ⟨U i, componentSubcategory_retract (R i)⟩
  comp Y X := ⟨X.obj ⊗ Y.obj, componentSubcategory_tensor X.property Y.property⟩
  whiskerLeft Y _ _ f := ObjectProperty.homMk (f.hom ▷ Y.obj)
  whiskerRight f X := ObjectProperty.homMk (X.obj ◁ f.hom)
  associator Z Y X := ObjectProperty.isoMk _ (α_ X.obj Y.obj Z.obj).symm
  leftUnitor X := ObjectProperty.isoMk _
    ⟨X.obj ◁ (R _).i ≫ (ρ_ X.obj).hom, (ρ_ X.obj).inv ≫ X.obj ◁ (R _).r,
      componentSubcategory_rightUnitor_hom_inv (R _) X.obj,
      componentSubcategory_rightUnitor_inv_hom (R _) X.property⟩
  rightUnitor X := ObjectProperty.isoMk _
    ⟨(R _).i ▷ X.obj ≫ (λ_ X.obj).hom, (λ_ X.obj).inv ≫ (R _).r ▷ X.obj,
      componentSubcategory_leftUnitor_hom_inv (R _) X.obj,
      componentSubcategory_leftUnitor_inv_hom (R _) X.property⟩
  whiskerLeft_id Y X := ObjectProperty.hom_ext _ (id_whiskerRight X.obj Y.obj)
  whiskerLeft_comp Y _ _ _ f g := ObjectProperty.hom_ext _ (comp_whiskerRight f.hom g.hom Y.obj)
  id_whiskerLeft f := ObjectProperty.hom_ext _ (whiskerRight_retract_eq (R _) f.hom)
  comp_whiskerLeft Z Y _ _ f := ObjectProperty.hom_ext _ (whiskerRight_tensor f.hom Y.obj Z.obj)
  id_whiskerRight Y X := ObjectProperty.hom_ext _ (MonoidalCategory.whiskerLeft_id X.obj Y.obj)
  comp_whiskerRight f g X :=
    ObjectProperty.hom_ext _ (MonoidalCategory.whiskerLeft_comp X.obj f.hom g.hom)
  whiskerRight_id f := ObjectProperty.hom_ext _ (whiskerLeft_retract_eq (R _) f.hom)
  whiskerRight_comp f Y X := ObjectProperty.hom_ext _ (tensor_whiskerLeft X.obj Y.obj f.hom)
  whisker_assoc Z _ _ f X := ObjectProperty.hom_ext _ (whisker_assoc_symm X.obj f.hom Z.obj)
  whisker_exchange f g := ObjectProperty.hom_ext _ (whisker_exchange g.hom f.hom).symm
  pentagon _ _ _ _ := ObjectProperty.hom_ext _ pentagon_inv
  triangle Y X :=
    ObjectProperty.hom_ext _ (associator_inv_whiskerRight_retract (R _) X.obj Y.obj)

namespace ComponentIndex

variable {R : ∀ i, Retract (U i) (𝟙_ C)} {j i : ComponentIndex R}

/-- The object of `C` underlying a 1-morphism of the bicategory of components. -/
def homObj (X : j ⟶ i) : C :=
  X.obj

/-- The morphism of `C` underlying a 2-morphism of the bicategory of components. -/
def homMap {X Y : j ⟶ i} (f : X ⟶ Y) : homObj X ⟶ homObj Y :=
  f.hom

end ComponentIndex

section Multitensor

/-- The set `I` of objects of the bicategory of a multitensor category `C` over an
algebraically closed field `k`: the primitive idempotents of the algebra of endomorphisms of
the unit object of `C`. -/
@[nolint unusedArguments]
def PrimitiveUnitIdempotent (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [IsMultitensor k C] : Type v :=
  {p : End (𝟙_ C) // IsPrimitiveIdempotentElem p}

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsMultitensor k C]

variable {k C} in
/-- The summand `𝟙ₚ` of the unit object of a multitensor category at a primitive idempotent
`p` of its endomorphisms: the image of `p`. -/
noncomputable def unitSummand (p : PrimitiveUnitIdempotent k C) : C :=
  haveI := IsMultitensor.hasImages k C
  Limits.image (p.1 : 𝟙_ C ⟶ 𝟙_ C)

variable {k C} in
/-- The summand `𝟙ₚ` is a direct summand of the unit object: the inclusion of the image of `p`
into the unit object, followed by the projection of the unit object onto the image, is the
identity; the other composite is `p`. -/
noncomputable def unitSummandRetract (p : PrimitiveUnitIdempotent k C) :
    Retract (unitSummand p) (𝟙_ C) :=
  haveI := IsMultitensor.hasImages k C
  { i := Limits.image.ι (p.1 : 𝟙_ C ⟶ 𝟙_ C)
    r := Limits.factorThruImage (p.1 : 𝟙_ C ⟶ 𝟙_ C)
    retract := IsMultitensor.image_ι_comp_factorThruImage k _ p.2.isIdempotentElem.eq }

/-- The bicategory of a multitensor category `C` over an algebraically closed field `k`.

Its objects are the primitive idempotents `pᵢ` of the algebra of endomorphisms of the unit
object. With `𝟙ᵢ` the image of `pᵢ`, the category of 1-morphisms from `j` to `i` is the
component `C_ij = 𝟙ᵢ ⊗ C ⊗ 𝟙ⱼ`, a full subcategory of `C`; so a 2-morphism is a morphism of
`C`, with the composition and the identities of `C`. The composite of `Y : l ⟶ j` and
`X : j ⟶ i` is `X ⊗ Y`, and on 2-morphisms the composition is the tensor product of morphisms.
The identity 1-morphism of `i` is `𝟙ᵢ`. The associator is the associativity constraint of `C`,
and the unitors `X ⊗ 𝟙ⱼ ≅ X` and `𝟙ᵢ ⊗ X ≅ X` are the unit constraints of `C` composed with
the inclusions of `𝟙ⱼ` and `𝟙ᵢ` into the unit object.

See more: egno-tensor-categories p.86
Convention: Mathlib writes composition in diagrammatic order, so `Y ≫ X` is `X ⊗ Y`; `C_ij` is taken as the full subcategory of the objects on which `pᵢ` acts as the identity from the left and `pⱼ` from the right, which are the objects isomorphic to some `𝟙ᵢ ⊗ X ⊗ 𝟙ⱼ`. -/
noncomputable instance multitensorBicategory : Bicategory (PrimitiveUnitIdempotent k C) :=
  inferInstanceAs (Bicategory (ComponentIndex (unitSummandRetract (k := k) (C := C))))

namespace PrimitiveUnitIdempotent

variable {k C} {j i : PrimitiveUnitIdempotent k C}

/-- The object of `C` underlying a 1-morphism of the bicategory of the multitensor category
`C`. -/
def homObj (X : j ⟶ i) : C :=
  X.obj

/-- The morphism of `C` underlying a 2-morphism of the bicategory of the multitensor category
`C`. -/
def homMap {X Y : j ⟶ i} (f : X ⟶ Y) : homObj X ⟶ homObj Y :=
  f.hom

end PrimitiveUnitIdempotent

end Multitensor

end TensorCat
