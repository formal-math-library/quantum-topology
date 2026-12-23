/-
Gauge transformations of the associativity and unit constraints of a monoidal category.
-/
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Gauge transformations of a monoidal category

Let `C` be a monoidal category. An automorphism `u` of the tensor product functor
`⊗ : C × C ⥤ C`, with components `u_{X,Y} : X ⊗ Y ⟶ X ⊗ Y`, and an automorphism `ε` of the unit
object change the constraints of `C` and keep its tensor product and its unit object. The new
constraints are the ones for which the identity functor, with the tensor structure `(u, ε)`, is a
monoidal functor from `C` to the new monoidal category.

## Main definitions

* `Published.TensorCategory.gaugeTransform u ε`: the new monoidal structure on `C`.
* `Published.TensorCategory.gaugeTransformCoreMonoidal u ε`: the identity functor as a monoidal
  functor from `C` to its gauge transform.
-/

namespace Published.TensorCategory

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace GaugeTransform

/-- The automorphism `u_{X,Y}` of `X ⊗ Y` that belongs to an automorphism `u` of the tensor
product functor. -/
def component (u : tensor C ≅ tensor C) (X Y : C) : X ⊗ Y ≅ X ⊗ Y :=
  u.app (X, Y)

/-- The automorphisms `u_{X,Y}` are natural in `X` and `Y`. -/
@[reassoc]
theorem component_naturality (u : tensor C ≅ tensor C) {X Y X' Y' : C} (f : X ⟶ X')
    (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ (component u X' Y').hom = (component u X Y).hom ≫ (f ⊗ₘ g) :=
  u.hom.naturality (X := (X, Y)) (Y := (X', Y')) (f, g)

/-- The automorphisms `u_{X,Y}` are natural in `X`. -/
@[reassoc]
theorem component_naturality_left (u : tensor C ≅ tensor C) {X X' : C} (f : X ⟶ X') (Y : C) :
    f ▷ Y ≫ (component u X' Y).hom = (component u X Y).hom ≫ f ▷ Y := by
  simpa only [tensorHom_id] using component_naturality u f (𝟙 Y)

/-- The automorphisms `u_{X,Y}` are natural in `Y`. -/
@[reassoc]
theorem component_naturality_right (u : tensor C ≅ tensor C) (X : C) {Y Y' : C} (g : Y ⟶ Y') :
    X ◁ g ≫ (component u X Y').hom = (component u X Y).hom ≫ X ◁ g := by
  simpa only [id_tensorHom] using component_naturality u (𝟙 X) g

/-- The associativity constraint of the gauge transform: the composite of
`u_{X,Y} ⊗ Z` and `u_{X ⊗ Y,Z}`, the associativity constraint of `C`, and the inverses of
`u_{X,Y ⊗ Z}` and `X ⊗ u_{Y,Z}`. -/
def assoc (u : tensor C ≅ tensor C) (X Y Z : C) : (X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z) :=
  whiskerRightIso (component u X Y) Z ≪≫ component u (X ⊗ Y) Z ≪≫ α_ X Y Z ≪≫
    (component u X (Y ⊗ Z)).symm ≪≫ whiskerLeftIso X (component u Y Z).symm

/-- The associativity constraint of the gauge transform fits the hexagon of a monoidal functor
with tensor structure `u`. -/
@[reassoc]
theorem assoc_comp (u : tensor C ≅ tensor C) (X Y Z : C) :
    (assoc u X Y Z).hom ≫ X ◁ (component u Y Z).hom ≫ (component u X (Y ⊗ Z)).hom =
      (component u X Y).hom ▷ Z ≫ (component u (X ⊗ Y) Z).hom ≫ (α_ X Y Z).hom := by
  simp [assoc]

/-- The associativity constraint of the gauge transform is natural. -/
theorem assoc_naturality (u : tensor C ≅ tensor C) {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C} (f₁ : X₁ ⟶ Y₁)
    (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ (assoc u Y₁ Y₂ Y₃).hom =
      (assoc u X₁ X₂ X₃).hom ≫ (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)) := by
  have h₁ : ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ (component u Y₁ Y₂).hom ▷ Y₃ =
      (component u X₁ X₂).hom ▷ X₃ ≫ ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      component_naturality, Category.comp_id, Category.id_comp]
  have h₂ : (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)) ≫ Y₁ ◁ (component u Y₂ Y₃).hom =
      X₁ ◁ (component u X₂ X₃).hom ≫ (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)) := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      component_naturality, Category.comp_id, Category.id_comp]
  rw [← cancel_mono (Y₁ ◁ (component u Y₂ Y₃).hom ≫ (component u Y₁ (Y₂ ⊗ Y₃)).hom),
    Category.assoc, Category.assoc, assoc_comp, reassoc_of% h₁, reassoc_of% h₂,
    component_naturality, assoc_comp_assoc, component_naturality_assoc, associator_naturality]

/-- The associativity constraint of the gauge transform satisfies the pentagon identity. -/
theorem pentagon (u : tensor C ≅ tensor C) (W X Y Z : C) :
    (assoc u W X Y).hom ▷ Z ≫ (assoc u W (X ⊗ Y) Z).hom ≫ W ◁ (assoc u X Y Z).hom =
      (assoc u (W ⊗ X) Y Z).hom ≫ (assoc u W X (Y ⊗ Z)).hom := by
  have e₁ := congrArg (W ◁ ·) (assoc_comp u X Y Z)
  have e₂ := assoc_naturality u (𝟙 W) (component u X Y).hom (𝟙 Z)
  have e₃ := assoc_naturality u (𝟙 W) (𝟙 X) (component u Y Z).hom
  have e₄ := congrArg (· ▷ Z) (assoc_comp u W X Y)
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight] at e₁ e₄
  simp only [id_tensorHom, tensorHom_id, id_whiskerRight] at e₂ e₃
  rw [← cancel_mono (W ◁ X ◁ (component u Y Z).hom ≫ W ◁ (component u X (Y ⊗ Z)).hom ≫
    (component u W (X ⊗ Y ⊗ Z)).hom)]
  simp only [Category.assoc]
  rw [reassoc_of% e₁, component_naturality_right, ← reassoc_of% e₂, assoc_comp_assoc,
    reassoc_of% e₄, component_naturality_left_assoc, MonoidalCategory.pentagon,
    ← reassoc_of% e₃, assoc_comp, component_naturality_left_assoc u _ (Y ⊗ Z), assoc_comp_assoc,
    ← associator_naturality_left_assoc,
    ← component_naturality_left_assoc u ((component u W X).hom ▷ Y) Z, ← comp_whiskerRight_assoc,
    component_naturality_left, comp_whiskerRight_assoc]

/-- The unit constraints `ε ⊗ X ≫ u_{1,X} ≫ λ_X` and `X ⊗ ε ≫ u_{X,1} ≫ ρ_X` of the gauge
transform satisfy the triangle identity. -/
theorem triangle (u : tensor C ≅ tensor C) (ε : 𝟙_ C ⟶ 𝟙_ C) (X Y : C) :
    (assoc u X (𝟙_ C) Y).hom ≫ X ◁ (ε ▷ Y ≫ (component u (𝟙_ C) Y).hom ≫ (λ_ Y).hom) =
      (X ◁ ε ≫ (component u X (𝟙_ C)).hom ≫ (ρ_ X).hom) ▷ Y := by
  have e := assoc_naturality u (𝟙 X) ε (𝟙 Y)
  simp only [id_tensorHom, tensorHom_id] at e
  rw [← cancel_mono (component u X Y).hom]
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [← reassoc_of% e, component_naturality_right, assoc_comp_assoc, MonoidalCategory.triangle,
    component_naturality_left]

end GaugeTransform

open GaugeTransform

/-- The gauge transform of a monoidal category `C` by an automorphism `u` of its tensor product
functor, with components `u_{X,Y} : X ⊗ Y ⟶ X ⊗ Y`, and an automorphism `ε` of its unit object.
It is the monoidal structure on the category `C` with the tensor product and the unit object of
`C` and with the constraints

* `(u_{X,Y} ⊗ Z) ≫ u_{X ⊗ Y,Z} ≫ α_{X,Y,Z} ≫ u_{X,Y ⊗ Z}⁻¹ ≫ (X ⊗ u_{Y,Z}⁻¹)`,
* `(ε ⊗ X) ≫ u_{𝟙,X} ≫ λ_X` and `(X ⊗ ε) ≫ u_{X,𝟙} ≫ ρ_X`,

where `α`, `λ` and `ρ` are the associativity constraint and the left and right unit constraints
of `C`.

See more: kitaev-anyons p.90
See more: egno-tensor-categories p.293 -/
@[instance_reducible]
def gaugeTransform (u : tensor C ≅ tensor C) (ε : 𝟙_ C ≅ 𝟙_ C) : MonoidalCategory C where
  tensorObj X Y := X ⊗ Y
  whiskerLeft X _ _ f := X ◁ f
  whiskerRight f Y := f ▷ Y
  tensorHom f g := f ⊗ₘ g
  tensorUnit := 𝟙_ C
  associator X Y Z := assoc u X Y Z
  leftUnitor X := whiskerRightIso ε X ≪≫ component u (𝟙_ C) X ≪≫ λ_ X
  rightUnitor X := whiskerLeftIso X ε ≪≫ component u X (𝟙_ C) ≪≫ ρ_ X
  tensorHom_def f g := MonoidalCategory.tensorHom_def f g
  id_tensorHom_id X Y := MonoidalCategory.id_tensorHom_id X Y
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := MonoidalCategory.tensorHom_comp_tensorHom f₁ f₂ g₁ g₂
  whiskerLeft_id X Y := MonoidalCategory.whiskerLeft_id X Y
  id_whiskerRight X Y := MonoidalCategory.id_whiskerRight X Y
  associator_naturality f₁ f₂ f₃ := assoc_naturality u f₁ f₂ f₃
  leftUnitor_naturality {X Y} f := by
    change 𝟙_ C ◁ f ≫ ε.hom ▷ Y ≫ (component u (𝟙_ C) Y).hom ≫ (λ_ Y).hom =
      (ε.hom ▷ X ≫ (component u (𝟙_ C) X).hom ≫ (λ_ X).hom) ≫ f
    simp only [Category.assoc, ← leftUnitor_naturality, whisker_exchange_assoc,
      component_naturality_right_assoc]
  rightUnitor_naturality {X Y} f := by
    change f ▷ 𝟙_ C ≫ Y ◁ ε.hom ≫ (component u Y (𝟙_ C)).hom ≫ (ρ_ Y).hom =
      (X ◁ ε.hom ≫ (component u X (𝟙_ C)).hom ≫ (ρ_ X).hom) ≫ f
    simp only [Category.assoc, ← rightUnitor_naturality, ← whisker_exchange_assoc,
      component_naturality_left_assoc]
  pentagon W X Y Z := GaugeTransform.pentagon u W X Y Z
  triangle X Y := GaugeTransform.triangle u ε.hom X Y

/-- The identity functor of `C`, as a monoidal functor from the monoidal category `C` to its gauge
transform by `(u, ε)`: its tensor structure consists of the automorphisms `u_{X,Y}` of `X ⊗ Y`, and
its unit isomorphism is `ε`.

See more: kitaev-anyons p.100 -/
def gaugeTransformCoreMonoidal (u : tensor C ≅ tensor C) (ε : 𝟙_ C ≅ 𝟙_ C) :
    @Functor.CoreMonoidal C _ _ C _ (gaugeTransform u ε) (𝟭 C) :=
  @Functor.CoreMonoidal.mk C _ _ C _ (gaugeTransform u ε) (𝟭 C) ε (component u)
    (component_naturality_left u) (fun X _ => component_naturality_right u X _)
    (fun X Y Z => (assoc_comp u X Y Z).symm) (fun _ => rfl) (fun _ => rfl)

end Published.TensorCategory
