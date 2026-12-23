/-
The diagonal component categories of a monoidal category, with the components of the unit
object as their unit objects.
-/
import Canon.TensorCat.UnitComponent
import Canon.Lemmas.CategoryTheory.EpiMonoIdempotent
import Canon.Lemmas.TensorCat.RetractCorner
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# The diagonal component categories `C_ii`

For a component `𝟙_i` of the unit object of a monoidal category `C`, the diagonal component
`C_ii = 𝟙_i ⊗ C ⊗ 𝟙_i` is the full subcategory of `C` on the objects isomorphic to
`𝟙_i ⊗ Y ⊗ 𝟙_i` for some object `Y`. It is closed under the tensor product of `C` and is a
monoidal category with unit object `𝟙_i`; the unit object of `C` does not lie in it, unless
`𝟙_i` is the whole unit object.

* `TensorCat.UnitComponent.diagonal c`: the objects of the diagonal component of `c`.
* `TensorCat.UnitComponent.diagonalMonoidalCategory c`: its monoidal structure.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

namespace UnitComponent

/-- A component `𝟙_i` of the unit object is a direct summand of the unit object: its inclusion
followed by its projection is the identity of `𝟙_i`. -/
def retract (c : UnitComponent C) : Retract c.obj (𝟙_ C) where
  i := c.ι
  r := c.π
  retract :=
    have := c.epi_π
    have := c.mono_ι
    comp_eq_id_of_epi_of_mono_of_idem c.π c.ι (by rw [c.π_comp_ι, c.idem_comp_idem])

/-- The objects of the diagonal component `C_ii = 𝟙_i ⊗ C ⊗ 𝟙_i` of a component `𝟙_i` of the
unit object of `C`: the objects of `C` that are isomorphic to `𝟙_i ⊗ Y ⊗ 𝟙_i` for some object
`Y` of `C`. -/
def diagonal (c : UnitComponent C) : ObjectProperty C :=
  fun X => ∃ Y : C, Nonempty (X ≅ c.obj ⊗ Y ⊗ c.obj)

/-- The idempotent of a component acts as the identity, from the left and from the right, on
the objects of its diagonal component. -/
theorem componentSubcategory_of_diagonal (c : UnitComponent C) {X : C} (hX : c.diagonal X) :
    componentSubcategory (c.retract.r ≫ c.retract.i) (c.retract.r ≫ c.retract.i) X :=
  (exists_iso_retract_tensor_iff c.retract X).1 hX

/-- The diagonal component category `C_ii` of a monoidal category `C`, for a component `𝟙_i`
of the unit object of `C`, as a monoidal category: the full subcategory of `C` on the objects
isomorphic to `𝟙_i ⊗ Y ⊗ 𝟙_i` for some object `Y` of `C`, which is closed under the tensor
product of `C`, with the monoidal structure restricted from `C`.

The tensor product of objects and of morphisms and the associativity constraint are those
of `C`. The unit object is `𝟙_i`, and the unit constraints `𝟙_i ⊗ X ≅ X` and `X ⊗ 𝟙_i ≅ X`
are those of `C` composed with the inclusion of `𝟙_i` into the unit object of `C`; their
inverses use the projection. For `X = 𝟙_i` they are the canonical isomorphism
`𝟙_i ⊗ 𝟙_i ≅ 𝟙_i`.

The source takes `C` to be a multiring category over an algebraically closed field; there
`C_ii` is additive and linear with the structures of `C`, which are Mathlib's structures on a
full subcategory, and the endomorphisms of its unit object are the scalars.

Convention: the category `C_ii` is the full subcategory `c.diagonal.FullSubcategory` of `C`, closed under isomorphisms, with Mathlib's category structure on a full subcategory; `C` is any monoidal category in which the morphisms between two objects form an abelian group.

See more: egno-tensor-categories p.86; egno-tensor-categories p.86 -/
instance diagonalMonoidalCategory (c : UnitComponent C) :
    MonoidalCategory c.diagonal.FullSubcategory where
  tensorObj X Y := ⟨X.obj ⊗ Y.obj, by
    obtain ⟨_, ⟨e⟩⟩ := X.property
    obtain ⟨_, ⟨e'⟩⟩ := Y.property
    exact exists_iso_retract_tensor_of_tensor e e'⟩
  whiskerLeft X _ _ f := ObjectProperty.homMk (X.obj ◁ f.hom)
  whiskerRight f Y := ObjectProperty.homMk (f.hom ▷ Y.obj)
  tensorHom f g := ObjectProperty.homMk (f.hom ⊗ₘ g.hom)
  tensorUnit := ⟨c.obj, exists_iso_retract_tensor_self c.retract⟩
  associator X Y Z := ObjectProperty.isoMk _ (α_ X.obj Y.obj Z.obj)
  leftUnitor X := ObjectProperty.isoMk _
    ⟨c.ι ▷ X.obj ≫ (λ_ X.obj).hom, (λ_ X.obj).inv ≫ c.π ▷ X.obj,
      componentSubcategory_leftUnitor_hom_inv c.retract X.obj,
      componentSubcategory_leftUnitor_inv_hom c.retract
        (c.componentSubcategory_of_diagonal X.property)⟩
  rightUnitor X := ObjectProperty.isoMk _
    ⟨X.obj ◁ c.ι ≫ (ρ_ X.obj).hom, (ρ_ X.obj).inv ≫ X.obj ◁ c.π,
      componentSubcategory_rightUnitor_hom_inv c.retract X.obj,
      componentSubcategory_rightUnitor_inv_hom c.retract
        (c.componentSubcategory_of_diagonal X.property)⟩
  tensorHom_def f g := ObjectProperty.hom_ext _ (tensorHom_def f.hom g.hom)
  id_tensorHom_id X Y := ObjectProperty.hom_ext _ (id_tensorHom_id X.obj Y.obj)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    ObjectProperty.hom_ext _ (tensorHom_comp_tensorHom f₁.hom f₂.hom g₁.hom g₂.hom)
  whiskerLeft_id X Y := ObjectProperty.hom_ext _ (MonoidalCategory.whiskerLeft_id X.obj Y.obj)
  id_whiskerRight X Y := ObjectProperty.hom_ext _ (id_whiskerRight X.obj Y.obj)
  associator_naturality f₁ f₂ f₃ :=
    ObjectProperty.hom_ext _ (associator_naturality f₁.hom f₂.hom f₃.hom)
  leftUnitor_naturality {X Y} f := ObjectProperty.hom_ext _ (by
    change c.obj ◁ f.hom ≫ c.ι ▷ Y.obj ≫ (λ_ Y.obj).hom =
      (c.ι ▷ X.obj ≫ (λ_ X.obj).hom) ≫ f.hom
    rw [whisker_exchange_assoc, leftUnitor_naturality, Category.assoc])
  rightUnitor_naturality {X Y} f := ObjectProperty.hom_ext _ (by
    change f.hom ▷ c.obj ≫ Y.obj ◁ c.ι ≫ (ρ_ Y.obj).hom =
      (X.obj ◁ c.ι ≫ (ρ_ X.obj).hom) ≫ f.hom
    rw [← whisker_exchange_assoc, rightUnitor_naturality, Category.assoc])
  pentagon W X Y Z := ObjectProperty.hom_ext _ (pentagon W.obj X.obj Y.obj Z.obj)
  triangle X Y := ObjectProperty.hom_ext _ (by
    change (α_ X.obj c.obj Y.obj).hom ≫ X.obj ◁ (c.ι ▷ Y.obj ≫ (λ_ Y.obj).hom) =
      (X.obj ◁ c.ι ≫ (ρ_ X.obj).hom) ▷ Y.obj
    rw [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, ← triangle,
      associator_naturality_middle_assoc])

end UnitComponent

end TensorCat
