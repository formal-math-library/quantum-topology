/-
The formal deformations of a tensor category, as tensor categories over formal power series.
-/
import Canon.Published3.Category.LinearMonoidalCategory
import Canon.TensorCat.Deformation
import Canon.TensorCat.Deformation.MonoidalCategory

/-!
# The tensor category of a formal deformation

Let `C` be a tensor category that is linear over a field `K`.  A formal deformation of its structure
maps gives a tensor category that is linear over the ring `K⟦x⟧` of formal power series, with the
objects of `C` and with formal power series of morphisms of `C` as morphisms.

## Main definitions

* `Published3.FormalExtension.tensorCategory`: the tensor category of a formal deformation.
* `Published3.FormalExtension.inclusion`: the functor from `C` to the category of power series given
  by constant series.
-/

namespace Published3.FormalExtension

open CategoryTheory TensorCat FormalExt
open scoped MonoidalCategory PowerSeries

universe w v u

/-- The inclusion of a preadditive category `C` in the category with the same objects and with formal
power series of morphisms of `C` as morphisms: an object goes to itself and a morphism `f` to the
constant series `f + 0 x + 0 x² + …`.

See more: standard textbooks -/
def inclusion (C : Type u) [Category.{v} C] [Preadditive C] : C ⥤ FormalExt C where
  obj := of
  map f := const f
  map_id _ := rfl
  map_comp := const_comp

variable (K : Type w) [Field K] {C : Type u} [Category.{v} C] [Preadditive C] [Linear K C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear K C]

/-- A power series of scalars comes out of the tensor product with an object on the left. -/
theorem whiskerLeft_smul (a : K⟦X⟧) (Z : C) {X Y : C} (f : of X ⟶ of Y) :
    whiskerLeft Z (a • f) = a • whiskerLeft Z f := by
  rw [smul_eq_scalar_comp, smul_eq_scalar_comp, whiskerLeft_comp, whiskerLeft_scalar]

/-- A power series of scalars comes out of the tensor product with an object on the right. -/
theorem smul_whiskerRight (a : K⟦X⟧) {X Y : C} (f : of X ⟶ of Y) (Z : C) :
    whiskerRight (a • f) Z = a • whiskerRight f Z := by
  rw [smul_eq_scalar_comp, smul_eq_scalar_comp, whiskerRight_comp, whiskerRight_scalar]

/-- The tensor category of a **formal deformation** `D` of a tensor category `C` that is linear over
a field `K`.  It is linear over the ring `K⟦x⟧` of formal power series.

The objects are those of `C`.  A morphism is a power series `∑ fₙ xⁿ` whose coefficients `fₙ` are
morphisms of `C`; power series are composed, and multiplied by power series of scalars, by the
Cauchy product.  The tensor product of objects and the unit object are those of `C`, a power series
is tensored with an object coefficient by coefficient, and the associativity and unit isomorphisms
are those of `D`.

See more: crane-yetter-deformations-tensor-categories p.2 -/
noncomputable def tensorCategory (D : FormalDeformation C) :
    LinearMonoidalCategory.{w, v, u} K⟦X⟧ :=
  let _ : MonoidalCategory (FormalExt C) :=
    { tensorObj X Y := of (X.as ⊗ Y.as)
      whiskerLeft X Y₁ Y₂ f := whiskerLeft X.as (Y := Y₁.as) (Z := Y₂.as) f
      whiskerRight {X₁ X₂} f Y := whiskerRight (X := X₁.as) (Y := X₂.as) f Y.as
      tensorUnit := of (𝟙_ C)
      associator X Y Z := D.assoc X.as Y.as Z.as
      leftUnitor X := D.leftUnitor X.as
      rightUnitor X := D.rightUnitor X.as
      tensorHom_def _ _ := rfl
      id_tensorHom_id X Y := by
        change whiskerRight (𝟙 (of X.as)) Y.as ≫ whiskerLeft X.as (𝟙 (of Y.as)) = 𝟙 _
        rw [whiskerRight_id, whiskerLeft_id, Category.id_comp]
      tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ f₂ g₁ g₂ :=
        tensor_comp (X₁ := X₁.as) (Y₁ := Y₁.as) (Z₁ := Z₁.as) (X₂ := X₂.as) (Y₂ := Y₂.as)
          (Z₂ := Z₂.as) f₁ f₂ g₁ g₂
      whiskerLeft_id X Y := whiskerLeft_id X.as Y.as
      id_whiskerRight X Y := whiskerRight_id X.as Y.as
      associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ :=
        assoc_naturality_series (fun X Y Z => (D.assoc X Y Z).hom) D.assoc_naturality
          (X₁ := X₁.as) (X₂ := X₂.as) (X₃ := X₃.as) (Y₁ := Y₁.as) (Y₂ := Y₂.as) (Y₃ := Y₃.as)
          f₁ f₂ f₃
      leftUnitor_naturality {X Y} f :=
        series_naturality _ _ (whiskerLeft (𝟙_ C) (Y := X.as) (Z := Y.as) f) f
          fun i => D.leftUnitor_naturality (f i)
      rightUnitor_naturality {X Y} f :=
        series_naturality _ _ (whiskerRight (X := X.as) (Y := Y.as) f (𝟙_ C)) f
          fun i => D.rightUnitor_naturality (f i)
      pentagon W X Y Z := D.pentagon W.as X.as Y.as Z.as
      triangle X Y := D.triangle X.as Y.as }
  let _ : MonoidalPreadditive (FormalExt C) :=
    { whiskerLeft_zero := hom_ext fun _ => MonoidalPreadditive.whiskerLeft_zero
      zero_whiskerRight := hom_ext fun _ => MonoidalPreadditive.zero_whiskerRight
      whiskerLeft_add f g := hom_ext fun n => MonoidalPreadditive.whiskerLeft_add (f n) (g n)
      add_whiskerRight f g := hom_ext fun n => MonoidalPreadditive.add_whiskerRight (f n) (g n) }
  { carrier := FormalExt C
    monoidalLinear :=
      { whiskerLeft_smul X Y Z a f := whiskerLeft_smul K a X.as (X := Y.as) (Y := Z.as) f
        smul_whiskerRight a Y Z f X := smul_whiskerRight K a (X := Y.as) (Y := Z.as) f X.as } }

end Published3.FormalExtension
