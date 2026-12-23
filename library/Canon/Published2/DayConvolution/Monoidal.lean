import Canon.Lemmas.Links2.DayConvolution.Coherence

/-!
# The monoidal category of linear presheaves

Let `C` be a linear monoidal category such that any two linear presheaves on `C` have a Day
convolution. With a chosen Day convolution as tensor product and the presheaf represented by the unit
of `C` as unit, the linear presheaves on `C` are a monoidal category.

## Main definitions

* `Published2.DayConvolution.monoidalCategory d`: the monoidal structure of Day convolution.
-/

universe v u

noncomputable section

namespace Published2.DayConvolution

open CategoryTheory MonoidalCategory
open CategoryTheory.Linear (LeftModule DayConvolution yonedaModule)

variable {k : Type v} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The **Day convolution monoidal structure** on the category of linear presheaves on a linear
monoidal category `C`. The tensor product of two presheaves is their Day convolution, the unit is the
presheaf represented by the unit of `C`, and the associator and the unitors are induced by those of
`C`.

See more: gjs-finiteness-skein-modules p.6
Convention: a Day convolution `d F G` is chosen for all presheaves `F` and `G`; it is unique up to isomorphism and exists when `C` is small, as on the page. -/
@[instance_reducible]
def monoidalCategory (d : ∀ F G : LeftModule k C, DayConvolution k F G) :
    MonoidalCategory (LeftModule k C) :=
  letI : MonoidalCategoryStruct (LeftModule k C) :=
    { tensorObj := fun F G => (d F G).obj
      whiskerLeft := fun F _ _ b => map (d _ _) (d _ _) (𝟙 F) b
      whiskerRight := fun a G => map (d _ _) (d _ _) a (𝟙 G)
      tensorHom := fun a b => map (d _ _) (d _ _) a b
      tensorUnit := (yonedaModule k C).obj (𝟙_ C)
      associator := fun F G H => associator (d F G) (d _ H) (d G H) (d F _)
      leftUnitor := fun F => leftUnitor (d _ F)
      rightUnitor := fun F => rightUnitor (d F _) }
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun _ _ => map_id _)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun _ _ _ _ => map_comp _ _ _ _ _ _ _)
    (associator_naturality := fun _ _ _ => associator_naturality _ _ _ _ _ _ _ _ _ _ _)
    (leftUnitor_naturality := fun _ => leftUnitor_naturality _ _ _)
    (rightUnitor_naturality := fun _ => rightUnitor_naturality _ _ _)
    (pentagon := fun _ _ _ _ => pentagon _ _ _ _ _ _ _ _ _ _ _ _)
    (triangle := fun _ _ => triangle _ _ _ _ _)

end Published2.DayConvolution
