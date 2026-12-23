/-
The action of formal gauge transformations on the formal deformations of a tensor category.
-/
import Canon.Lemmas.TensorCat.FormalExt
import Canon.Published.TensorCat.FormalGauge
import Canon.TensorCat.Deformation

/-!
# Gauge transforms of formal deformations

The formal gauge transformations of a preadditive monoidal category `C` are the structure maps
of monoidal functors between formal deformations of `C` whose underlying functor is the identity.
They are composed and inverted like the functors, and a gauge transformation carries every formal
deformation of `C` to another one, its gauge transform.

## Main definitions

* `Published.TensorCat.FormalGauge.trans`: the composite of two gauge transformations.
* `Published.TensorCat.FormalGauge.symm`: the inverse of a gauge transformation.
* `Published.TensorCat.FormalGauge.transform`: the gauge transform of a formal deformation.
-/

namespace Published.TensorCat

open CategoryTheory MonoidalCategory
open _root_.TensorCat _root_.TensorCat.FormalExt

universe v u

namespace FormalGauge

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- The composite of two formal gauge transformations: the structure maps of the composite of
the two monoidal functors, `g` first.

See more: standard textbooks -/
def trans (g h : FormalGauge C) : FormalGauge C where
  tensor X Y := g.tensor X Y ≪≫ h.tensor X Y
  tensor_zero X Y := by
    rw [Iso.trans_hom, comp_apply_zero, g.tensor_zero, h.tensor_zero]
    exact Category.comp_id _
  tensor_naturality f₁ f₂ := by
    rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, g.tensor_naturality, Category.assoc,
      h.tensor_naturality, Category.assoc]
  unit := g.unit ≪≫ h.unit
  unit_zero := by
    rw [Iso.trans_hom, comp_apply_zero, g.unit_zero, h.unit_zero]
    exact Category.comp_id _

/-- The inverse of a formal gauge transformation: its structure maps are inverse to those of
`g`. -/
def symm (g : FormalGauge C) : FormalGauge C where
  tensor X Y := (g.tensor X Y).symm
  tensor_zero X Y := iso_inv_zero_of_hom_zero _ (g.tensor_zero X Y)
  tensor_naturality f₁ f₂ := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, ← g.tensor_naturality,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  unit := g.unit.symm
  unit_zero := iso_inv_zero_of_hom_zero _ g.unit_zero

/-- The structure maps of a gauge transformation are natural for power series in the first
argument. -/
@[reassoc]
theorem whiskerRight_tensor (g : FormalGauge C) {X Y : C} (f : of X ⟶ of Y) (Z : C) :
    FormalExt.whiskerRight f Z ≫ (g.tensor Y Z).hom =
      (g.tensor X Z).hom ≫ FormalExt.whiskerRight f Z :=
  natural_whiskerRight (fun X Y => (g.tensor X Y).hom) g.tensor_naturality f Z

/-- The structure maps of a gauge transformation are natural for power series in the second
argument. -/
@[reassoc]
theorem whiskerLeft_tensor (g : FormalGauge C) (X : C) {Y Z : C} (f : of Y ⟶ of Z) :
    FormalExt.whiskerLeft X f ≫ (g.tensor X Z).hom =
      (g.tensor X Y).hom ≫ FormalExt.whiskerLeft X f :=
  natural_whiskerLeft (fun X Y => (g.tensor X Y).hom) g.tensor_naturality X f

/-- The coefficients of the structure maps of a gauge transformation are natural. -/
theorem tensor_naturality_apply (g : FormalGauge C) {X₁ X₂ Y₁ Y₂ : C} (f₁ : X₁ ⟶ Y₁)
    (f₂ : X₂ ⟶ Y₂) (n : ℕ) :
    (f₁ ⊗ₘ f₂) ≫ (g.tensor Y₁ Y₂).hom n = (g.tensor X₁ X₂).hom n ≫ (f₁ ⊗ₘ f₂) := by
  have h := congrFun (g.tensor_naturality f₁ f₂) n
  rwa [const_comp_apply, comp_const_apply] at h

variable [MonoidalPreadditive C]

/-- The structure map of a gauge transformation at the threefold tensor product
`(X ⊗ Y) ⊗ Z`. -/
def tensorLeft (g : FormalGauge C) (X Y Z : C) : of ((X ⊗ Y) ⊗ Z) ≅ of ((X ⊗ Y) ⊗ Z) :=
  g.tensor (X ⊗ Y) Z ≪≫ whiskerRightIso (g.tensor X Y) Z

/-- The structure map of a gauge transformation at the threefold tensor product
`X ⊗ (Y ⊗ Z)`. -/
def tensorRight (g : FormalGauge C) (X Y Z : C) : of (X ⊗ (Y ⊗ Z)) ≅ of (X ⊗ (Y ⊗ Z)) :=
  g.tensor X (Y ⊗ Z) ≪≫ whiskerLeftIso X (g.tensor Y Z)

theorem tensorLeft_hom_zero (g : FormalGauge C) (X Y Z : C) :
    (g.tensorLeft X Y Z).hom 0 = 𝟙 ((X ⊗ Y) ⊗ Z) := by
  change ((g.tensor (X ⊗ Y) Z).hom ≫ FormalExt.whiskerRight (g.tensor X Y).hom Z) 0 = _
  rw [comp_apply_zero, g.tensor_zero]
  change 𝟙 _ ≫ (g.tensor X Y).hom 0 ▷ Z = _
  rw [g.tensor_zero, id_whiskerRight, Category.comp_id]

theorem tensorRight_hom_zero (g : FormalGauge C) (X Y Z : C) :
    (g.tensorRight X Y Z).hom 0 = 𝟙 (X ⊗ (Y ⊗ Z)) := by
  change ((g.tensor X (Y ⊗ Z)).hom ≫ FormalExt.whiskerLeft X (g.tensor Y Z).hom) 0 = _
  rw [comp_apply_zero, g.tensor_zero]
  change 𝟙 _ ≫ X ◁ (g.tensor Y Z).hom 0 = _
  rw [g.tensor_zero, MonoidalCategory.whiskerLeft_id, Category.comp_id]

@[reassoc]
theorem tensorLeft_naturality (g : FormalGauge C) {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C} (f₁ : X₁ ⟶ Y₁)
    (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    const ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ (g.tensorLeft Y₁ Y₂ Y₃).hom =
      (g.tensorLeft X₁ X₂ X₃).hom ≫ const ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) := by
  have h : const ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ FormalExt.whiskerRight (g.tensor Y₁ Y₂).hom Y₃ =
      FormalExt.whiskerRight (g.tensor X₁ X₂).hom X₃ ≫ const ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) := by
    apply hom_ext
    intro n
    rw [const_comp_apply, comp_const_apply]
    change ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ (g.tensor Y₁ Y₂).hom n ▷ Y₃ =
      (g.tensor X₁ X₂).hom n ▷ X₃ ≫ ((f₁ ⊗ₘ f₂) ⊗ₘ f₃)
    rw [tensorHom_comp_whiskerRight, tensor_naturality_apply, whiskerRight_comp_tensorHom]
  change const ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ (g.tensor (Y₁ ⊗ Y₂) Y₃).hom ≫ _ =
    ((g.tensor (X₁ ⊗ X₂) X₃).hom ≫ _) ≫ const ((f₁ ⊗ₘ f₂) ⊗ₘ f₃)
  rw [← Category.assoc, g.tensor_naturality, Category.assoc, Category.assoc]
  exact congrArg _ h

@[reassoc]
theorem tensorRight_naturality (g : FormalGauge C) {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C} (f₁ : X₁ ⟶ Y₁)
    (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    const (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)) ≫ (g.tensorRight Y₁ Y₂ Y₃).hom =
      (g.tensorRight X₁ X₂ X₃).hom ≫ const (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)) := by
  have h : const (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)) ≫ FormalExt.whiskerLeft Y₁ (g.tensor Y₂ Y₃).hom =
      FormalExt.whiskerLeft X₁ (g.tensor X₂ X₃).hom ≫ const (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)) := by
    apply hom_ext
    intro n
    rw [const_comp_apply, comp_const_apply]
    change (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)) ≫ Y₁ ◁ (g.tensor Y₂ Y₃).hom n =
      X₁ ◁ (g.tensor X₂ X₃).hom n ≫ (f₁ ⊗ₘ (f₂ ⊗ₘ f₃))
    rw [tensorHom_comp_whiskerLeft, tensor_naturality_apply, whiskerLeft_comp_tensorHom]
  change const (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)) ≫ (g.tensor Y₁ (Y₂ ⊗ Y₃)).hom ≫ _ =
    ((g.tensor X₁ (X₂ ⊗ X₃)).hom ≫ _) ≫ const (f₁ ⊗ₘ (f₂ ⊗ₘ f₃))
  rw [← Category.assoc, g.tensor_naturality, Category.assoc, Category.assoc]
  exact congrArg _ h

/-- The associator of the gauge transform of a formal deformation. -/
def transformAssoc (g : FormalGauge C) (D : FormalDeformation C) (X Y Z : C) :
    of ((X ⊗ Y) ⊗ Z) ≅ of (X ⊗ (Y ⊗ Z)) :=
  (g.tensorLeft X Y Z).symm ≪≫ D.assoc X Y Z ≪≫ g.tensorRight X Y Z

/-- The structure maps of a gauge transformation are compatible with the associator of a formal
deformation and that of its gauge transform. -/
@[reassoc]
theorem tensor_transformAssoc (g : FormalGauge C) (D : FormalDeformation C) (X Y Z : C) :
    (g.tensor (X ⊗ Y) Z).hom ≫ FormalExt.whiskerRight (g.tensor X Y).hom Z ≫
        (g.transformAssoc D X Y Z).hom =
      (D.assoc X Y Z).hom ≫ (g.tensor X (Y ⊗ Z)).hom ≫
        FormalExt.whiskerLeft X (g.tensor Y Z).hom :=
  (Category.assoc _ _ _).symm.trans
    (Iso.hom_inv_id_assoc (g.tensorLeft X Y Z)
      ((D.assoc X Y Z).hom ≫ (g.tensorRight X Y Z).hom))

theorem transformAssoc_zero (g : FormalGauge C) (D : FormalDeformation C) (X Y Z : C) :
    (g.transformAssoc D X Y Z).hom 0 = (α_ X Y Z).hom := by
  rw [transformAssoc, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, comp_apply_zero,
    comp_apply_zero, D.assoc_zero, g.tensorRight_hom_zero,
    iso_inv_zero_of_hom_zero _ (g.tensorLeft_hom_zero X Y Z)]
  exact (Category.id_comp _).trans (Category.comp_id _)

theorem transformAssoc_naturality (g : FormalGauge C) (D : FormalDeformation C)
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    const ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ (g.transformAssoc D Y₁ Y₂ Y₃).hom =
      (g.transformAssoc D X₁ X₂ X₃).hom ≫ const (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)) := by
  rw [← cancel_epi (g.tensorLeft X₁ X₂ X₃).hom, ← Category.assoc, ← tensorLeft_naturality]
  simp only [transformAssoc, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← tensorRight_naturality, ← Category.assoc, D.assoc_naturality, Category.assoc]

@[reassoc]
theorem whiskerRight_whiskerRight_transformAssoc (g : FormalGauge C) (D : FormalDeformation C)
    {X X' : C} (f : of X ⟶ of X') (Y Z : C) :
    FormalExt.whiskerRight (FormalExt.whiskerRight f Y) Z ≫ (g.transformAssoc D X' Y Z).hom =
      (g.transformAssoc D X Y Z).hom ≫ FormalExt.whiskerRight f (Y ⊗ Z) := by
  apply series_naturality
  intro i
  have h := g.transformAssoc_naturality D (f i) (𝟙 Y) (𝟙 Z)
  simpa [FormalExt.whiskerRight] using h

@[reassoc]
theorem whiskerRight_whiskerLeft_transformAssoc (g : FormalGauge C) (D : FormalDeformation C)
    (X : C) {Y Y' : C} (f : of Y ⟶ of Y') (Z : C) :
    FormalExt.whiskerRight (FormalExt.whiskerLeft X f) Z ≫ (g.transformAssoc D X Y' Z).hom =
      (g.transformAssoc D X Y Z).hom ≫
        FormalExt.whiskerLeft X (FormalExt.whiskerRight f Z) := by
  apply series_naturality
  intro i
  have h := g.transformAssoc_naturality D (𝟙 X) (f i) (𝟙 Z)
  simpa [FormalExt.whiskerRight, FormalExt.whiskerLeft] using h

@[reassoc]
theorem whiskerLeft_transformAssoc (g : FormalGauge C) (D : FormalDeformation C)
    (X Y : C) {Z Z' : C} (f : of Z ⟶ of Z') :
    FormalExt.whiskerLeft (X ⊗ Y) f ≫ (g.transformAssoc D X Y Z').hom =
      (g.transformAssoc D X Y Z).hom ≫
        FormalExt.whiskerLeft X (FormalExt.whiskerLeft Y f) := by
  apply series_naturality
  intro i
  have h := g.transformAssoc_naturality D (𝟙 X) (𝟙 Y) (f i)
  simpa [FormalExt.whiskerLeft] using h

theorem transformAssoc_pentagon (g : FormalGauge C) (D : FormalDeformation C) (W X Y Z : C) :
    FormalExt.whiskerRight (g.transformAssoc D W X Y).hom Z ≫
        (g.transformAssoc D W (X ⊗ Y) Z).hom ≫
          FormalExt.whiskerLeft W (g.transformAssoc D X Y Z).hom =
      (g.transformAssoc D (W ⊗ X) Y Z).hom ≫ (g.transformAssoc D W X (Y ⊗ Z)).hom := by
  have h₁ := congrArg (fun f => FormalExt.whiskerRight f Z) (g.tensor_transformAssoc D W X Y)
  have h₃ := congrArg (FormalExt.whiskerLeft W) (g.tensor_transformAssoc D X Y Z)
  simp only [FormalExt.whiskerRight_comp, FormalExt.whiskerLeft_comp] at h₁ h₃
  rw [← cancel_epi (g.tensor ((W ⊗ X) ⊗ Y) Z ≪≫ whiskerRightIso (g.tensorLeft W X Y) Z).hom]
  change ((g.tensor ((W ⊗ X) ⊗ Y) Z).hom ≫ FormalExt.whiskerRight
    ((g.tensor (W ⊗ X) Y).hom ≫ FormalExt.whiskerRight (g.tensor W X).hom Y) Z) ≫ _ =
    ((g.tensor ((W ⊗ X) ⊗ Y) Z).hom ≫ FormalExt.whiskerRight
    ((g.tensor (W ⊗ X) Y).hom ≫ FormalExt.whiskerRight (g.tensor W X).hom Y) Z) ≫ _
  simp only [FormalExt.whiskerRight_comp, Category.assoc]
  rw [reassoc_of% h₁, ← whiskerRight_tensor_assoc, whiskerRight_whiskerLeft_transformAssoc_assoc,
    tensor_transformAssoc_assoc, h₃, ← whiskerLeft_tensor_assoc]
  rw [whiskerRight_whiskerRight_transformAssoc_assoc, tensor_transformAssoc_assoc,
    reassoc_of% FormalExt.whisker_exchange (g.tensor W X).hom (g.tensor Y Z).hom,
    whiskerLeft_transformAssoc, tensor_transformAssoc_assoc, ← reassoc_of% D.pentagon W X Y Z]

/-- The structure map of a gauge transformation at the tensor product `𝟙_ C ⊗ X`, with the
structure map of the unit object in the first factor. -/
def unitTensor (g : FormalGauge C) (X : C) : of (𝟙_ C ⊗ X) ≅ of (𝟙_ C ⊗ X) :=
  g.tensor (𝟙_ C) X ≪≫ whiskerRightIso g.unit X

/-- The structure map of a gauge transformation at the tensor product `X ⊗ 𝟙_ C`, with the
structure map of the unit object in the second factor. -/
def tensorUnit (g : FormalGauge C) (X : C) : of (X ⊗ 𝟙_ C) ≅ of (X ⊗ 𝟙_ C) :=
  g.tensor X (𝟙_ C) ≪≫ whiskerLeftIso X g.unit

theorem unitTensor_hom_zero (g : FormalGauge C) (X : C) :
    (g.unitTensor X).hom 0 = 𝟙 (𝟙_ C ⊗ X) := by
  change ((g.tensor (𝟙_ C) X).hom ≫ FormalExt.whiskerRight g.unit.hom X) 0 = _
  rw [comp_apply_zero, g.tensor_zero]
  change 𝟙 _ ≫ g.unit.hom 0 ▷ X = _
  rw [g.unit_zero, id_whiskerRight, Category.comp_id]

theorem tensorUnit_hom_zero (g : FormalGauge C) (X : C) :
    (g.tensorUnit X).hom 0 = 𝟙 (X ⊗ 𝟙_ C) := by
  change ((g.tensor X (𝟙_ C)).hom ≫ FormalExt.whiskerLeft X g.unit.hom) 0 = _
  rw [comp_apply_zero, g.tensor_zero]
  change 𝟙 _ ≫ X ◁ g.unit.hom 0 = _
  rw [g.unit_zero, MonoidalCategory.whiskerLeft_id, Category.comp_id]

theorem unitTensor_naturality (g : FormalGauge C) {X Y : C} (f : X ⟶ Y) :
    const (𝟙_ C ◁ f) ≫ (g.unitTensor Y).hom = (g.unitTensor X).hom ≫ const (𝟙_ C ◁ f) := by
  change const (𝟙_ C ◁ f) ≫ (g.tensor (𝟙_ C) Y).hom ≫ FormalExt.whiskerRight g.unit.hom Y =
    ((g.tensor (𝟙_ C) X).hom ≫ FormalExt.whiskerRight g.unit.hom X) ≫ const (𝟙_ C ◁ f)
  rw [← whiskerLeft_const, whiskerLeft_tensor_assoc, FormalExt.whisker_exchange, Category.assoc]

theorem tensorUnit_naturality (g : FormalGauge C) {X Y : C} (f : X ⟶ Y) :
    const (f ▷ 𝟙_ C) ≫ (g.tensorUnit Y).hom = (g.tensorUnit X).hom ≫ const (f ▷ 𝟙_ C) := by
  change const (f ▷ 𝟙_ C) ≫ (g.tensor Y (𝟙_ C)).hom ≫ FormalExt.whiskerLeft Y g.unit.hom =
    ((g.tensor X (𝟙_ C)).hom ≫ FormalExt.whiskerLeft X g.unit.hom) ≫ const (f ▷ 𝟙_ C)
  rw [← whiskerRight_const, whiskerRight_tensor_assoc, ← FormalExt.whisker_exchange,
    Category.assoc]

/-- The left unitor of the gauge transform of a formal deformation. -/
def transformLeftUnitor (g : FormalGauge C) (D : FormalDeformation C) (X : C) :
    of (𝟙_ C ⊗ X) ≅ of X :=
  (g.unitTensor X).symm ≪≫ D.leftUnitor X

/-- The right unitor of the gauge transform of a formal deformation. -/
def transformRightUnitor (g : FormalGauge C) (D : FormalDeformation C) (X : C) :
    of (X ⊗ 𝟙_ C) ≅ of X :=
  (g.tensorUnit X).symm ≪≫ D.rightUnitor X

@[reassoc]
theorem tensor_transformLeftUnitor (g : FormalGauge C) (D : FormalDeformation C) (X : C) :
    (g.tensor (𝟙_ C) X).hom ≫ FormalExt.whiskerRight g.unit.hom X ≫
      (g.transformLeftUnitor D X).hom = (D.leftUnitor X).hom :=
  (Category.assoc _ _ _).symm.trans (Iso.hom_inv_id_assoc (g.unitTensor X) _)

@[reassoc]
theorem tensor_transformRightUnitor (g : FormalGauge C) (D : FormalDeformation C) (X : C) :
    (g.tensor X (𝟙_ C)).hom ≫ FormalExt.whiskerLeft X g.unit.hom ≫
      (g.transformRightUnitor D X).hom = (D.rightUnitor X).hom :=
  (Category.assoc _ _ _).symm.trans (Iso.hom_inv_id_assoc (g.tensorUnit X) _)

theorem transformLeftUnitor_zero (g : FormalGauge C) (D : FormalDeformation C) (X : C) :
    (g.transformLeftUnitor D X).hom 0 = (λ_ X).hom := by
  rw [transformLeftUnitor, Iso.trans_hom, Iso.symm_hom, comp_apply_zero, D.leftUnitor_zero,
    iso_inv_zero_of_hom_zero _ (g.unitTensor_hom_zero X)]
  exact Category.id_comp _

theorem transformRightUnitor_zero (g : FormalGauge C) (D : FormalDeformation C) (X : C) :
    (g.transformRightUnitor D X).hom 0 = (ρ_ X).hom := by
  rw [transformRightUnitor, Iso.trans_hom, Iso.symm_hom, comp_apply_zero, D.rightUnitor_zero,
    iso_inv_zero_of_hom_zero _ (g.tensorUnit_hom_zero X)]
  exact Category.id_comp _

theorem transformLeftUnitor_naturality (g : FormalGauge C) (D : FormalDeformation C) {X Y : C}
    (f : X ⟶ Y) : const (𝟙_ C ◁ f) ≫ (g.transformLeftUnitor D Y).hom =
      (g.transformLeftUnitor D X).hom ≫ const f := by
  rw [← cancel_epi (g.unitTensor X).hom, ← Category.assoc, ← unitTensor_naturality]
  simp only [transformLeftUnitor, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.hom_inv_id_assoc]
  exact D.leftUnitor_naturality f

theorem transformRightUnitor_naturality (g : FormalGauge C) (D : FormalDeformation C) {X Y : C}
    (f : X ⟶ Y) : const (f ▷ 𝟙_ C) ≫ (g.transformRightUnitor D Y).hom =
      (g.transformRightUnitor D X).hom ≫ const f := by
  rw [← cancel_epi (g.tensorUnit X).hom, ← Category.assoc, ← tensorUnit_naturality]
  simp only [transformRightUnitor, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.hom_inv_id_assoc]
  exact D.rightUnitor_naturality f

theorem transform_triangle (g : FormalGauge C) (D : FormalDeformation C) (X Y : C) :
    (g.transformAssoc D X (𝟙_ C) Y).hom ≫
        FormalExt.whiskerLeft X (g.transformLeftUnitor D Y).hom =
      FormalExt.whiskerRight (g.transformRightUnitor D X).hom Y := by
  have h₁ := congrArg (FormalExt.whiskerLeft X) (g.tensor_transformLeftUnitor D Y)
  have h₂ := congrArg (fun f => FormalExt.whiskerRight f Y) (g.tensor_transformRightUnitor D X)
  simp only [FormalExt.whiskerRight_comp, FormalExt.whiskerLeft_comp] at h₁ h₂
  rw [← cancel_epi (g.tensor (X ⊗ 𝟙_ C) Y ≪≫ whiskerRightIso (g.tensorUnit X) Y).hom]
  change ((g.tensor (X ⊗ 𝟙_ C) Y).hom ≫ FormalExt.whiskerRight
    ((g.tensor X (𝟙_ C)).hom ≫ FormalExt.whiskerLeft X g.unit.hom) Y) ≫ _ =
    ((g.tensor (X ⊗ 𝟙_ C) Y).hom ≫ FormalExt.whiskerRight
    ((g.tensor X (𝟙_ C)).hom ≫ FormalExt.whiskerLeft X g.unit.hom) Y) ≫ _
  simp only [FormalExt.whiskerRight_comp, Category.assoc]
  rw [h₂, whiskerRight_whiskerLeft_transformAssoc_assoc, tensor_transformAssoc_assoc, h₁,
    ← whiskerLeft_tensor, ← whiskerRight_tensor, reassoc_of% D.triangle X Y]

/-- The gauge transform of a formal deformation `D` by a gauge transformation `g`: the formal
deformation to which the identity functor, with the structure maps `g`, is a monoidal functor
from `D`. Here `g` is read as maps `F (X ⊗ Y) ⟶ F X ⊗ F Y` and `F (𝟙_ C) ⟶ 𝟙_ C` for the identity
functor `F`, so that the new associator is the composite of the inverse of the structure map at
`(X ⊗ Y) ⊗ Z`, of the associator of `D` and of the structure map at `X ⊗ (Y ⊗ Z)`.

See more: standard notion (gauge transformations of the associator and the unit constraints)
See more: crane-yetter-deformations-tensor-categories p.2
See more: crane-yetter-deformations-tensor-categories p.4 -/
def transform (g : FormalGauge C) (D : FormalDeformation C) : FormalDeformation C where
  assoc := g.transformAssoc D
  assoc_zero := g.transformAssoc_zero D
  assoc_naturality := g.transformAssoc_naturality D
  leftUnitor := g.transformLeftUnitor D
  leftUnitor_zero := g.transformLeftUnitor_zero D
  leftUnitor_naturality := g.transformLeftUnitor_naturality D
  rightUnitor := g.transformRightUnitor D
  rightUnitor_zero := g.transformRightUnitor_zero D
  rightUnitor_naturality := g.transformRightUnitor_naturality D
  pentagon := g.transformAssoc_pentagon D
  triangle := g.transform_triangle D

end FormalGauge

end Published.TensorCat
