/-
The relative centre of a fusion category over a symmetric category.
-/
import Canon.Lemmas.Links.TensorCategory.FusionCategory
import Canon.Lemmas.TensorCat.WittGroup.RelativeCenters
import Canon.Published.TensorCategory.FusionOver

/-!
# The relative centre of a fusion category over a symmetric category

Let `A` be a fusion category over the symmetric category `E`, that is, let `E` be embedded in the
Drinfeld centre `Z(A)`. The relative centre `Z_{/E}(A)` is the centralizer of `E` in `Z(A)`.

* `Published.TensorCategory.FusionCategoryOver.relativeCenter`: the class of its objects.
* `Published.TensorCategory.FusionCategoryOver.relativeCenterOver`: the relative centre as a braided
  fusion category over `E`.
-/

noncomputable section

universe w v v₁ u u₁

open CategoryTheory MonoidalCategory Limits TensorCat

namespace Published.TensorCategory

namespace FusionCategoryOver

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [SymmetricCategory E] [HasFiniteBiproducts E] [MonoidalPreadditive E]
  [MonoidalLinear k E] {A : Type u} [Category.{v} A] [Abelian A] [Linear k A] [MonoidalCategory A]
  [MonoidalPreadditive A] [MonoidalLinear k A] [RigidCategory A] [IsFusionCategory k A]
  (S : FusionCategoryOver k E A)

/-- The embedding `E ⥤ Z(A)` of a fusion category `A` over `E`, with values in the library's
Drinfeld centre `TensorCat.DrinfeldCenter A`. -/
def toCenter : E ⥤ DrinfeldCenter A :=
  S.toFunctor

instance : S.toCenter.Full :=
  S.full

instance : S.toCenter.Faithful :=
  S.faithful

instance : S.toCenter.Additive where
  map_add {_ _ f g} := DrinfeldCenter.hom_ext
    ((S.additive.map_add (f := f) (g := g)).trans (DrinfeldCenter.forget_map_add _ _).symm)

instance : S.toCenter.Linear k where
  map_smul f r := DrinfeldCenter.hom_ext
    ((S.linear.map_smul f r).trans (DrinfeldCenter.forget_map_smul k r _).symm)

instance : S.toCenter.Monoidal :=
  letI : BraidedCategory (Center A) := reverseBraiding (Center A)
  S.braided.toMonoidal

instance : S.toCenter.Braided where
  braided X Y := by
    have h : Functor.LaxMonoidal.μ S.toCenter Y X ≫ S.toCenter.map (β_ Y X).hom =
        (β_ (S.toCenter.obj X) (S.toCenter.obj Y)).inv ≫ Functor.LaxMonoidal.μ S.toCenter X Y :=
      let _ : BraidedCategory (Center A) := reverseBraiding (Center A)
      S.braided.braided Y X
    have hs : (β_ X Y).hom = (β_ Y X).inv :=
      ((Iso.eq_inv_comp _).2 (SymmetricCategory.symmetry Y X)).trans (Category.comp_id _)
    rw [hs, ← Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, ← Functor.map_comp,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]

/-- The objects of the relative centre `Z_{/E}(A)`: the centralizer of `E` in the Drinfeld centre
`Z(A)`, that is, the objects of `Z(A)` whose double braiding with the image of each object of `E`
is the identity. -/
def relativeCenter : ObjectProperty (DrinfeldCenter A) :=
  centralizer S.toCenter.essImage

instance : IsThickMonoidal S.relativeCenter := by
  unfold relativeCenter
  infer_instance

/-- The image of `E` lies in the relative centre, since `E` is symmetric. -/
theorem relativeCenter_toCenter_obj (X : E) : S.relativeCenter (S.toCenter.obj X) :=
  essImage_le_centralizer_essImage S.toCenter _ (S.toCenter.obj_mem_essImage X)

/-- The objects of the relative centre centralize the image of `E`. -/
theorem centralize_of_relativeCenter {Z : DrinfeldCenter A} (h : S.relativeCenter Z) (X : E) :
    Centralize (S.toCenter.obj X) Z :=
  (h _ (S.toCenter.obj_mem_essImage X)).symm

/-- The relative centre is a fusion category, over an algebraically closed field of characteristic
zero. -/
theorem isFusion_relativeCenter [IsAlgClosed k] [CharZero k] :
    IsFusion k S.relativeCenter.FullSubcategory := by
  have := isFusion_of_isFusionCategory k A
  have : IsFusion k (DrinfeldCenter A) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  exact IsThickMonoidal.isFusion_fullSubcategory k _

/-- The *relative centre* `Z_{/E}(A)` of a fusion category `A` over the symmetric category `E`, a
braided fusion category over `E`. It is the full subcategory of the Drinfeld centre `Z(A)` on the
objects of `FusionCategoryOver.relativeCenter`, the centralizer of `E` in `Z(A)`, with the tensor
product and the braiding of `Z(A)`. The embedding of `E` in it is that of `E` in `Z(A)`, with the
same structure morphisms; its values centralize `E` because `E` is symmetric, and are transparent
in the relative centre by the definition of the latter.

See more: lan-kong-wen-modular-extensions p.27
See more: lan-kong-wen-modular-extensions p.12 -/
def relativeCenterOver [IsAlgClosed k] [CharZero k] :
    BraidedFusionCategoryOver k E S.relativeCenter.FullSubcategory where
  toFunctor := S.relativeCenter.lift S.toCenter S.relativeCenter_toCenter_obj
  braided :=
    { toMonoidal := SubcategoryLift.monoidal _ S.toCenter _
      braided := fun X Y =>
        ObjectProperty.hom_ext _ (Functor.Braided.braided (F := S.toCenter) X Y) }
  additive := SubcategoryLift.additive _ S.toCenter _
  linear := SubcategoryLift.linear _ S.toCenter _
  obj_mem_mugerCenter X Y :=
    Centralize.of_map S.relativeCenter.ι (S.centralize_of_relativeCenter Y.property X)
  isFusion := S.isFusion_relativeCenter
  full := ⟨fun q => ⟨S.toCenter.preimage q.hom,
    ObjectProperty.hom_ext _ (S.toCenter.map_preimage q.hom)⟩⟩
  faithful := ⟨fun h => S.toCenter.map_injective (congrArg (fun m => m.hom) h)⟩

end FusionCategoryOver

end Published.TensorCategory
