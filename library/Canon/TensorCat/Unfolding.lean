/-
The unfolded 2-category of a multifusion category.
-/
import Canon.TensorCat.MultifusionComponent
import Canon.Lemmas.TensorCat.ComponentCategoryLink
import Canon.Lemmas.TensorCat.RetractWhisker
import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# The unfolded 2-category of a multifusion category

The unit object of a multifusion category `D` is a direct sum of simple objects `I_i`, indexed
by the primitive idempotents `p_i` of its ring of endomorphisms. The unfolded 2-category of `D`
has these indices as objects, the component category `D_{i,j}` of the objects `X` with
`X ⊗ I_i ≅ X ≅ I_j ⊗ X` as category of 1-morphisms from `i` to `j`, the tensor product of `D`
as composition and the objects `I_i` as identity 1-morphisms.

* `TensorCat.Unfolding k D`: the objects of the unfolded 2-category of `D`.
* `TensorCat.Unfolding.bicategory`: its structure of a 2-category.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

/-- The objects of the unfolded 2-category of a multifusion category `D` over `k`: the indices
`i` of the simple direct summands `I_i` of the unit object, given as the idempotents `p_i` of
the components of the unit object. -/
def Unfolding (k : Type w) [Field k] (D : Type u) [Category.{v} D] [Preadditive D]
    [Linear k D] [MonoidalCategory D] [IsMultifusion k D] : Type v :=
  {p : 𝟙_ D ⟶ 𝟙_ D // ∃ c : UnitComponent D, c.idem = p}

namespace Unfolding

variable {k : Type w} [Field k] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [IsMultifusion k D]

/-- A component `I_i` of the unit object for the index `i`: an image of the idempotent `p_i`,
with its inclusion and its projection. -/
noncomputable def component (i : Unfolding k D) : UnitComponent D :=
  i.2.choose

/-- The unfolded 2-category of a multifusion category `D` over a field `k`. Its objects are the
indices `i` of the simple direct summands `I_i` of the unit object of `D`. The category of
1-morphisms from `i` to `j` is the component category `D_{i,j}`, the full subcategory of `D`
whose simple objects are the simple objects `X` with `I_j ⊗ X ≠ 0` and `X ⊗ I_i ≠ 0`, for which
`X ⊗ I_i ≅ X ≅ I_j ⊗ X`; the 2-morphisms are the morphisms of `D`. The composite of
`X : i ⟶ j` and `Y : j ⟶ l` is `Y ⊗ X`, the identity 1-morphism of `i` is `I_i`, and the
associativity and unit constraints are those of `D`: the associativity constraint of
`(X, Y, Z)` is the inverse of the associativity constraint of `(Z, Y, X)` in `D`, and the unit
constraints `X ⊗ I_i ≅ X` and `I_j ⊗ X ≅ X` are those of `D` composed with the inclusions of
`I_i` and `I_j` into the unit object.

Convention: composition is written in Mathlib's order, so that `X ≫ Y` is `Y ⊗ X`; the object `I_i` is an image of the idempotent `p_i`, chosen with `Classical.choice`, and two choices give isomorphic objects and the same categories of 1-morphisms.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.15; douglas-reutter-fusion-2-categories-4-manifolds p.15 -/
noncomputable instance bicategory : Bicategory (Unfolding k D) where
  Hom i j := (componentCategory k j.component i.component).FullSubcategory
  homCategory _ _ := ObjectProperty.FullSubcategory.category _
  id i := ⟨i.component.obj, componentCategory_obj k i.component⟩
  comp f g := ⟨g.obj ⊗ f.obj, g.property.tensor f.property⟩
  whiskerLeft f _ _ η := ObjectProperty.homMk (η.hom ▷ f.obj)
  whiskerRight η h := ObjectProperty.homMk (h.obj ◁ η.hom)
  associator f g h := ObjectProperty.isoMk _ (α_ h.obj g.obj f.obj).symm
  leftUnitor {i _} f := ObjectProperty.isoMk _
    ⟨f.obj ◁ i.component.ι ≫ (ρ_ f.obj).hom, (ρ_ f.obj).inv ≫ f.obj ◁ i.component.π,
      componentSubcategory_rightUnitor_hom_inv i.component.retract f.obj,
      componentSubcategory_rightUnitor_inv_hom i.component.retract
        f.property.componentSubcategory_retract⟩
  rightUnitor {_ j} f := ObjectProperty.isoMk _
    ⟨j.component.ι ▷ f.obj ≫ (λ_ f.obj).hom, (λ_ f.obj).inv ≫ j.component.π ▷ f.obj,
      componentSubcategory_leftUnitor_hom_inv j.component.retract f.obj,
      componentSubcategory_leftUnitor_inv_hom j.component.retract
        f.property.componentSubcategory_retract⟩
  whiskerLeft_id f g := ObjectProperty.hom_ext _ (id_whiskerRight g.obj f.obj)
  whiskerLeft_comp f _ _ _ η θ := ObjectProperty.hom_ext _ (comp_whiskerRight η.hom θ.hom f.obj)
  id_whiskerLeft {i _ _ _} η :=
    ObjectProperty.hom_ext _ (whiskerRight_retract_eq i.component.retract η.hom)
  comp_whiskerLeft f g _ _ η := ObjectProperty.hom_ext _ (whiskerRight_tensor η.hom g.obj f.obj)
  id_whiskerRight f g := ObjectProperty.hom_ext _ (MonoidalCategory.whiskerLeft_id g.obj f.obj)
  comp_whiskerRight η θ h :=
    ObjectProperty.hom_ext _ (MonoidalCategory.whiskerLeft_comp h.obj η.hom θ.hom)
  whiskerRight_id {_ j _ _} η :=
    ObjectProperty.hom_ext _ (whiskerLeft_retract_eq j.component.retract η.hom)
  whiskerRight_comp η g h := ObjectProperty.hom_ext _ (tensor_whiskerLeft h.obj g.obj η.hom)
  whisker_assoc f _ _ η h := ObjectProperty.hom_ext _ (whisker_assoc_symm h.obj η.hom f.obj)
  whisker_exchange η θ := ObjectProperty.hom_ext _ (whisker_exchange θ.hom η.hom).symm
  pentagon f g h i := ObjectProperty.hom_ext _
    (pentagon_inv (W := i.obj) (X := h.obj) (Y := g.obj) (Z := f.obj))
  triangle {_ j _} f g := ObjectProperty.hom_ext _
    (associator_inv_whiskerRight_retract j.component.retract g.obj f.obj)

end Unfolding

end TensorCat
