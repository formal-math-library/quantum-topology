import Canon.PrTensor.Presentation.Proofs.Duals.SquareZero.Category
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The tensor product of square-zero extensions

On a square-zero extension of a monoidal preadditive category the tensor product of `(a, m)` and
`(b, n)` is `(a ⊗ b, a ⊗ n ⊞ m ⊗ b)`: two parts of degree one multiply to zero. It is monoidal,
and braided when the category is, by the given braiding on every summand.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open ZeroObject

namespace BraidedDualizability.BrTensModel.Duals

universe v u w

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasBinaryBiproducts C]

namespace SquareZero

section Summands

variable {A B W : C}

/-- Maps out of a tensored sum are given on the summands. -/
theorem whiskerRight_biprod_ext (Z : C) {f g : (A ⊞ B) ⊗ Z ⟶ W}
    (hA : (biprod.inl : A ⟶ A ⊞ B) ▷ Z ≫ f = (biprod.inl : A ⟶ A ⊞ B) ▷ Z ≫ g)
    (hB : (biprod.inr : B ⟶ A ⊞ B) ▷ Z ≫ f = (biprod.inr : B ⟶ A ⊞ B) ▷ Z ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← id_whiskerRight, ← biprod.total,
    MonoidalPreadditive.add_whiskerRight, comp_whiskerRight, comp_whiskerRight,
    Preadditive.add_comp, Preadditive.add_comp, Category.assoc, Category.assoc, Category.assoc,
    Category.assoc, hA, hB]

/-- Maps out of a sum tensored on the left are given on the summands. -/
theorem whiskerLeft_biprod_ext (Z : C) {f g : Z ⊗ (A ⊞ B) ⟶ W}
    (hA : Z ◁ (biprod.inl : A ⟶ A ⊞ B) ≫ f = Z ◁ (biprod.inl : A ⟶ A ⊞ B) ≫ g)
    (hB : Z ◁ (biprod.inr : B ⟶ A ⊞ B) ≫ f = Z ◁ (biprod.inr : B ⟶ A ⊞ B) ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← whiskerLeft_id, ← biprod.total,
    MonoidalPreadditive.whiskerLeft_add, whiskerLeft_comp, whiskerLeft_comp,
    Preadditive.add_comp, Preadditive.add_comp, Category.assoc, Category.assoc, Category.assoc,
    Category.assoc, hA, hB]

omit [MonoidalPreadditive C] in
/-- The first inclusion followed by the first projection, whiskered on the right, is the
identity. -/
@[reassoc (attr := simp)]
theorem inl_fst_whiskerRight (Z : C) :
    (biprod.inl : A ⟶ A ⊞ B) ▷ Z ≫ (biprod.fst : A ⊞ B ⟶ A) ▷ Z = 𝟙 _ := by
  simp [← comp_whiskerRight]

/-- The first inclusion followed by the second projection, whiskered on the right, vanishes. -/
@[reassoc (attr := simp)]
theorem inl_snd_whiskerRight (Z : C) :
    (biprod.inl : A ⟶ A ⊞ B) ▷ Z ≫ (biprod.snd : A ⊞ B ⟶ B) ▷ Z = 0 := by
  simp [← comp_whiskerRight]

/-- The second inclusion followed by the first projection, whiskered on the right, vanishes. -/
@[reassoc (attr := simp)]
theorem inr_fst_whiskerRight (Z : C) :
    (biprod.inr : B ⟶ A ⊞ B) ▷ Z ≫ (biprod.fst : A ⊞ B ⟶ A) ▷ Z = 0 := by
  simp [← comp_whiskerRight]

omit [MonoidalPreadditive C] in
/-- The second inclusion followed by the second projection, whiskered on the right, is the
identity. -/
@[reassoc (attr := simp)]
theorem inr_snd_whiskerRight (Z : C) :
    (biprod.inr : B ⟶ A ⊞ B) ▷ Z ≫ (biprod.snd : A ⊞ B ⟶ B) ▷ Z = 𝟙 _ := by
  simp [← comp_whiskerRight]

omit [MonoidalPreadditive C] in
/-- The first inclusion followed by the first projection, whiskered on the left, is the identity. -/
@[reassoc (attr := simp)]
theorem inl_fst_whiskerLeft (Z : C) :
    Z ◁ (biprod.inl : A ⟶ A ⊞ B) ≫ Z ◁ (biprod.fst : A ⊞ B ⟶ A) = 𝟙 _ := by
  simp [← whiskerLeft_comp]

/-- The first inclusion followed by the second projection, whiskered on the left, vanishes. -/
@[reassoc (attr := simp)]
theorem inl_snd_whiskerLeft (Z : C) :
    Z ◁ (biprod.inl : A ⟶ A ⊞ B) ≫ Z ◁ (biprod.snd : A ⊞ B ⟶ B) = 0 := by
  simp [← whiskerLeft_comp]

/-- The second inclusion followed by the first projection, whiskered on the left, vanishes. -/
@[reassoc (attr := simp)]
theorem inr_fst_whiskerLeft (Z : C) :
    Z ◁ (biprod.inr : B ⟶ A ⊞ B) ≫ Z ◁ (biprod.fst : A ⊞ B ⟶ A) = 0 := by
  simp [← whiskerLeft_comp]

omit [MonoidalPreadditive C] in
/-- The second inclusion followed by the second projection, whiskered on the left, is the
identity. -/
@[reassoc (attr := simp)]
theorem inr_snd_whiskerLeft (Z : C) :
    Z ◁ (biprod.inr : B ⟶ A ⊞ B) ≫ Z ◁ (biprod.snd : A ⊞ B ⟶ B) = 𝟙 _ := by
  simp [← whiskerLeft_comp]

omit [MonoidalPreadditive C] in
/-- The first inclusion followed by the first projection, whiskered on the right and then on the
left, is the identity. -/
@[reassoc (attr := simp)]
theorem inl_fst_whiskerRight_whiskerLeft (W' Z : C) :
    W' ◁ (biprod.inl : A ⟶ A ⊞ B) ▷ Z ≫ W' ◁ (biprod.fst : A ⊞ B ⟶ A) ▷ Z = 𝟙 _ := by
  simp [← whiskerLeft_comp]

/-- The first inclusion followed by the second projection, whiskered on the right and then on the
left, vanishes. -/
@[reassoc (attr := simp)]
theorem inl_snd_whiskerRight_whiskerLeft (W' Z : C) :
    W' ◁ (biprod.inl : A ⟶ A ⊞ B) ▷ Z ≫ W' ◁ (biprod.snd : A ⊞ B ⟶ B) ▷ Z = 0 := by
  simp [← whiskerLeft_comp]

/-- The second inclusion followed by the first projection, whiskered on the right and then on the
left, vanishes. -/
@[reassoc (attr := simp)]
theorem inr_fst_whiskerRight_whiskerLeft (W' Z : C) :
    W' ◁ (biprod.inr : B ⟶ A ⊞ B) ▷ Z ≫ W' ◁ (biprod.fst : A ⊞ B ⟶ A) ▷ Z = 0 := by
  simp [← whiskerLeft_comp]

omit [MonoidalPreadditive C] in
/-- The second inclusion followed by the second projection, whiskered on the right and then on
the left, is the identity. -/
@[reassoc (attr := simp)]
theorem inr_snd_whiskerRight_whiskerLeft (W' Z : C) :
    W' ◁ (biprod.inr : B ⟶ A ⊞ B) ▷ Z ≫ W' ◁ (biprod.snd : A ⊞ B ⟶ B) ▷ Z = 𝟙 _ := by
  simp [← whiskerLeft_comp]

/-- Maps out of a twice tensored sum are given on the summands. -/
theorem whiskerRight_biprod_ext₂ (Y Z : C) {f g : ((A ⊞ B) ⊗ Y) ⊗ Z ⟶ W}
    (hA : (biprod.inl : A ⟶ A ⊞ B) ▷ Y ▷ Z ≫ f = (biprod.inl : A ⟶ A ⊞ B) ▷ Y ▷ Z ≫ g)
    (hB : (biprod.inr : B ⟶ A ⊞ B) ▷ Y ▷ Z ≫ f = (biprod.inr : B ⟶ A ⊞ B) ▷ Y ▷ Z ≫ g) :
    f = g := by
  rw [← cancel_epi (α_ (A ⊞ B) Y Z).inv]
  refine whiskerRight_biprod_ext _ ?_ ?_
  · simp [hA]
  · simp [hB]

omit [MonoidalPreadditive C] in
/-- The first inclusion followed by the first projection, whiskered on the right and then on the
right, is the identity. -/
@[reassoc (attr := simp)]
theorem inl_fst_whiskerRight_whiskerRight (Y Z : C) :
    (biprod.inl : A ⟶ A ⊞ B) ▷ Y ▷ Z ≫ (biprod.fst : A ⊞ B ⟶ A) ▷ Y ▷ Z = 𝟙 _ := by
  simp [← comp_whiskerRight]

/-- The first inclusion followed by the second projection, whiskered on the right and then on the
right, vanishes. -/
@[reassoc (attr := simp)]
theorem inl_snd_whiskerRight_whiskerRight (Y Z : C) :
    (biprod.inl : A ⟶ A ⊞ B) ▷ Y ▷ Z ≫ (biprod.snd : A ⊞ B ⟶ B) ▷ Y ▷ Z = 0 := by
  simp [← comp_whiskerRight]

/-- The second inclusion followed by the first projection, whiskered on the right and then on the
right, vanishes. -/
@[reassoc (attr := simp)]
theorem inr_fst_whiskerRight_whiskerRight (Y Z : C) :
    (biprod.inr : B ⟶ A ⊞ B) ▷ Y ▷ Z ≫ (biprod.fst : A ⊞ B ⟶ A) ▷ Y ▷ Z = 0 := by
  simp [← comp_whiskerRight]

omit [MonoidalPreadditive C] in
/-- The second inclusion followed by the second projection, whiskered on the right and then on
the right, is the identity. -/
@[reassoc (attr := simp)]
theorem inr_snd_whiskerRight_whiskerRight (Y Z : C) :
    (biprod.inr : B ⟶ A ⊞ B) ▷ Y ▷ Z ≫ (biprod.snd : A ⊞ B ⟶ B) ▷ Y ▷ Z = 𝟙 _ := by
  simp [← comp_whiskerRight]

variable {A' B' : C}

omit [MonoidalPreadditive C] in
/-- The first inclusion followed by a sum of morphisms, whiskered on the right. -/
@[reassoc (attr := simp)]
theorem inl_map_whiskerRight (f : A ⟶ A') (g : B ⟶ B') (Z : C) :
    (biprod.inl : A ⟶ A ⊞ B) ▷ Z ≫ biprod.map f g ▷ Z =
      f ▷ Z ≫ (biprod.inl : A' ⟶ A' ⊞ B') ▷ Z := by
  simp [← comp_whiskerRight]

omit [MonoidalPreadditive C] in
/-- The second inclusion followed by a sum of morphisms, whiskered on the right. -/
@[reassoc (attr := simp)]
theorem inr_map_whiskerRight (f : A ⟶ A') (g : B ⟶ B') (Z : C) :
    (biprod.inr : B ⟶ A ⊞ B) ▷ Z ≫ biprod.map f g ▷ Z =
      g ▷ Z ≫ (biprod.inr : B' ⟶ A' ⊞ B') ▷ Z := by
  simp [← comp_whiskerRight]

omit [MonoidalPreadditive C] in
/-- The first inclusion followed by a morphism given on the summands, whiskered on
the right. -/
@[reassoc (attr := simp)]
theorem inl_desc_whiskerRight (f : A ⟶ W) (g : B ⟶ W) (Z : C) :
    (biprod.inl : A ⟶ A ⊞ B) ▷ Z ≫ biprod.desc f g ▷ Z = f ▷ Z := by
  simp [← comp_whiskerRight]

omit [MonoidalPreadditive C] in
/-- The second inclusion followed by a morphism given on the summands, whiskered on
the right. -/
@[reassoc (attr := simp)]
theorem inr_desc_whiskerRight (f : A ⟶ W) (g : B ⟶ W) (Z : C) :
    (biprod.inr : B ⟶ A ⊞ B) ▷ Z ≫ biprod.desc f g ▷ Z = g ▷ Z := by
  simp [← comp_whiskerRight]

omit [MonoidalPreadditive C] in
/-- The first inclusion followed by a morphism given on the summands, whiskered on
the left. -/
@[reassoc (attr := simp)]
theorem inl_desc_whiskerLeft (f : A ⟶ W) (g : B ⟶ W) (Z : C) :
    Z ◁ (biprod.inl : A ⟶ A ⊞ B) ≫ Z ◁ biprod.desc f g = Z ◁ f := by
  simp [← whiskerLeft_comp]

omit [MonoidalPreadditive C] in
/-- The second inclusion followed by a morphism given on the summands, whiskered on
the left. -/
@[reassoc (attr := simp)]
theorem inr_desc_whiskerLeft (f : A ⟶ W) (g : B ⟶ W) (Z : C) :
    Z ◁ (biprod.inr : B ⟶ A ⊞ B) ≫ Z ◁ biprod.desc f g = Z ◁ g := by
  simp [← whiskerLeft_comp]

variable {X Y : C}

omit [MonoidalPreadditive C] in
/-- The first inclusion followed by a sum of morphisms tensored on the left with a morphism. -/
@[reassoc (attr := simp)]
theorem inl_tensorHom_map_left (e : X ⟶ Y) (f : A ⟶ A') (g : B ⟶ B') :
    X ◁ (biprod.inl : A ⟶ A ⊞ B) ≫ (e ⊗ₘ biprod.map f g) =
      (e ⊗ₘ f) ≫ Y ◁ (biprod.inl : A' ⟶ A' ⊞ B') := by
  simp [MonoidalCategory.tensorHom_def, whisker_exchange_assoc, ← whiskerLeft_comp]

omit [MonoidalPreadditive C] in
/-- The second inclusion followed by a sum of morphisms tensored on the left with a morphism. -/
@[reassoc (attr := simp)]
theorem inr_tensorHom_map_left (e : X ⟶ Y) (f : A ⟶ A') (g : B ⟶ B') :
    X ◁ (biprod.inr : B ⟶ A ⊞ B) ≫ (e ⊗ₘ biprod.map f g) =
      (e ⊗ₘ g) ≫ Y ◁ (biprod.inr : B' ⟶ A' ⊞ B') := by
  simp [MonoidalCategory.tensorHom_def, whisker_exchange_assoc, ← whiskerLeft_comp]

omit [MonoidalPreadditive C] in
/-- The first inclusion followed by a sum of morphisms tensored on the right with a morphism. -/
@[reassoc (attr := simp)]
theorem inl_tensorHom_map_right (e : X ⟶ Y) (f : A ⟶ A') (g : B ⟶ B') :
    (biprod.inl : A ⟶ A ⊞ B) ▷ X ≫ (biprod.map f g ⊗ₘ e) =
      (f ⊗ₘ e) ≫ (biprod.inl : A' ⟶ A' ⊞ B') ▷ Y := by
  rw [MonoidalCategory.tensorHom_def, inl_map_whiskerRight_assoc, ← whisker_exchange,
    MonoidalCategory.tensorHom_def, Category.assoc]

omit [MonoidalPreadditive C] in
/-- The second inclusion followed by a sum of morphisms tensored on the right with a morphism. -/
@[reassoc (attr := simp)]
theorem inr_tensorHom_map_right (e : X ⟶ Y) (f : A ⟶ A') (g : B ⟶ B') :
    (biprod.inr : B ⟶ A ⊞ B) ▷ X ≫ (biprod.map f g ⊗ₘ e) =
      (g ⊗ₘ e) ≫ (biprod.inr : B' ⟶ A' ⊞ B') ▷ Y := by
  rw [MonoidalCategory.tensorHom_def, inr_map_whiskerRight_assoc, ← whisker_exchange,
    MonoidalCategory.tensorHom_def, Category.assoc]

variable [HasZeroObject C]

omit [HasBinaryBiproducts C] in
/-- Nothing but zero starts at the zero object tensored on the left. -/
theorem zero_tensor_eq_zero {Y : C} (f : (0 : C) ⊗ Y ⟶ W) : f = 0 := by
  rw [← Category.id_comp f, ← id_whiskerRight, id_zero, MonoidalPreadditive.zero_whiskerRight,
    zero_comp]

omit [HasBinaryBiproducts C] in
/-- Nothing but zero starts at the zero object tensored on the right. -/
theorem tensor_zero_eq_zero {Y : C} (f : Y ⊗ (0 : C) ⟶ W) : f = 0 := by
  rw [← Category.id_comp f, ← whiskerLeft_id, id_zero, MonoidalPreadditive.whiskerLeft_zero,
    zero_comp]

omit [HasBinaryBiproducts C] in
/-- Nothing but zero starts at a tensor product with a factor zero in the middle. -/
theorem tensor_zero_tensor_eq_zero {Y Z : C} (f : (Y ⊗ (0 : C)) ⊗ Z ⟶ W) : f = 0 := by
  rw [← Category.id_comp f, ← id_whiskerRight, tensor_zero_eq_zero (𝟙 (Y ⊗ (0 : C))),
    MonoidalPreadditive.zero_whiskerRight, zero_comp]

end Summands

/-- The tensor product of two pairs. -/
@[reducible]
def tensor (x y : SquareZero C) : SquareZero C :=
  ⟨x.zero' ⊗ y.zero', (x.zero' ⊗ y.one') ⊞ (x.one' ⊗ y.zero')⟩

/-- The associator. -/
@[simps!]
def assocIso (x y z : SquareZero C) : tensor (tensor x y) z ≅ tensor x (tensor y z) :=
  isoMk (α_ x.zero' y.zero' z.zero')
    { hom := biprod.desc ((α_ _ _ _).hom ≫ x.zero' ◁ biprod.inl ≫ biprod.inl)
        (biprod.fst ▷ z.zero' ≫ (α_ _ _ _).hom ≫ x.zero' ◁ biprod.inr ≫ biprod.inl +
          biprod.snd ▷ z.zero' ≫ (α_ _ _ _).hom ≫ biprod.inr)
      inv := biprod.desc (x.zero' ◁ biprod.fst ≫ (α_ _ _ _).inv ≫ biprod.inl +
          x.zero' ◁ biprod.snd ≫ (α_ _ _ _).inv ≫ biprod.inl ▷ z.zero' ≫ biprod.inr)
        ((α_ _ _ _).inv ≫ biprod.inr ▷ z.zero' ≫ biprod.inr)
      hom_inv_id := by
        refine biprod.hom_ext' _ _ (by simp) ?_
        refine whiskerRight_biprod_ext _ (by simp) (by simp)
      inv_hom_id := by
        refine biprod.hom_ext' _ _ ?_ (by simp)
        refine whiskerLeft_biprod_ext _ (by simp) (by simp) }

variable [HasZeroObject C]

/-- The left unitor. -/
@[simps!]
def leftUnitorIso (x : SquareZero C) : tensor ⟨𝟙_ C, 0⟩ x ≅ x :=
  isoMk (λ_ x.zero')
    { hom := biprod.fst ≫ (λ_ x.one').hom
      inv := (λ_ x.one').inv ≫ biprod.inl
      hom_inv_id := biprod.hom_ext' _ _ (by simp)
        ((zero_tensor_eq_zero _).trans (zero_tensor_eq_zero _).symm)
      inv_hom_id := by simp }

/-- The right unitor. -/
@[simps!]
def rightUnitorIso (x : SquareZero C) : tensor x ⟨𝟙_ C, 0⟩ ≅ x :=
  isoMk (ρ_ x.zero')
    { hom := biprod.snd ≫ (ρ_ x.one').hom
      inv := (ρ_ x.one').inv ≫ biprod.inr
      hom_inv_id := biprod.hom_ext' _ _
        ((tensor_zero_eq_zero _).trans (tensor_zero_eq_zero _).symm) (by simp)
      inv_hom_id := by simp }

/-- The tensor product, unit and coherence isomorphisms of pairs. -/
@[simps!]
instance monoidalCategoryStruct : MonoidalCategoryStruct (SquareZero C) where
  tensorObj := tensor
  whiskerLeft x {_ _} f := ⟨x.zero' ◁ f.zero',
    biprod.map (x.zero' ◁ f.one') (x.one' ◁ f.zero')⟩
  whiskerRight f x := ⟨f.zero' ▷ x.zero', biprod.map (f.zero' ▷ x.one') (f.one' ▷ x.zero')⟩
  tensorHom f g := ⟨f.zero' ⊗ₘ g.zero',
    biprod.map (f.zero' ⊗ₘ g.one') (f.one' ⊗ₘ g.zero')⟩
  tensorUnit := ⟨𝟙_ C, 0⟩
  associator := assocIso
  leftUnitor := leftUnitorIso
  rightUnitor := rightUnitorIso

/-- Pairs form a monoidal category. -/
instance monoidalCategory : MonoidalCategory (SquareZero C) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun x y ↦
      hom_ext (by simp) (biprod.hom_ext' _ _ (by simp) (by simp)))
    (id_tensorHom := fun x _ _ f ↦ by ext <;> simp)
    (tensorHom_id := fun f x ↦ by ext <;> simp)
    (tensorHom_comp_tensorHom := fun f g h i ↦
      hom_ext (by simp) (biprod.hom_ext' _ _ (by simp) (by simp)))
    (associator_naturality := fun {x₁ x₂ x₃ y₁ y₂ y₃} f g h ↦ by
      refine hom_ext (associator_naturality _ _ _) (biprod.hom_ext' _ _ ?_ ?_)
      · simp
      · refine whiskerRight_biprod_ext _ ?_ ?_ <;> simp)
    (leftUnitor_naturality := fun f ↦ by
      refine hom_ext (by simp [MonoidalCategory.tensorHom_def]) (biprod.hom_ext' _ _
        (by simp [MonoidalCategory.tensorHom_def])
        ((zero_tensor_eq_zero _).trans (zero_tensor_eq_zero _).symm)))
    (rightUnitor_naturality := fun f ↦ by
      refine hom_ext (by simp [MonoidalCategory.tensorHom_def]) (biprod.hom_ext' _ _
        ((tensor_zero_eq_zero _).trans (tensor_zero_eq_zero _).symm)
        (by simp [MonoidalCategory.tensorHom_def])))
    (pentagon := fun w x y z ↦ by
      refine hom_ext (by simp) (biprod.hom_ext' _ _ ?_ ?_)
      · simp
      · refine whiskerRight_biprod_ext _ ?_ ?_
        · simp
        · refine whiskerRight_biprod_ext₂ _ _ ?_ ?_ <;> simp)
    (triangle := fun x y ↦ by
      refine hom_ext (by simp) (biprod.hom_ext' _ _ (by simp) ?_)
      refine whiskerRight_biprod_ext _ ?_ ?_
      · exact (tensor_zero_tensor_eq_zero _).trans (tensor_zero_tensor_eq_zero _).symm
      · simp)

/-- The tensor product of pairs is additive. -/
instance monoidalPreadditive : MonoidalPreadditive (SquareZero C) where
  whiskerLeft_zero := by
    intros
    refine hom_ext (by simp) (biprod.hom_ext' _ _ ?_ ?_) <;> simp
  zero_whiskerRight := by
    intros
    refine hom_ext (by simp) (biprod.hom_ext' _ _ ?_ ?_) <;> simp
  whiskerLeft_add _ _ := by
    refine hom_ext (by simp) (biprod.hom_ext' _ _ ?_ ?_) <;> simp
  add_whiskerRight _ _ := by
    refine hom_ext (by simp) (biprod.hom_ext' _ _ ?_ ?_) <;> simp

/-- The tensor product of pairs is linear. -/
instance monoidalLinear {R : Type w} [Semiring R] [Linear R C] [MonoidalLinear R C] :
    MonoidalLinear R (SquareZero C) where
  whiskerLeft_smul _ _ _ _ _ := by
    refine hom_ext (by simp) (biprod.hom_ext' _ _ ?_ ?_) <;> simp
  smul_whiskerRight _ _ _ _ _ := by
    refine hom_ext (by simp) (biprod.hom_ext' _ _ ?_ ?_) <;> simp

section Braided

variable [BraidedCategory C]

/-- The braiding exchanges the two summands. -/
@[simps!]
def braidingIso (x y : SquareZero C) : tensor x y ≅ tensor y x :=
  isoMk (β_ x.zero' y.zero')
    { hom := biprod.desc ((β_ _ _).hom ≫ biprod.inr) ((β_ _ _).hom ≫ biprod.inl)
      inv := biprod.desc ((β_ _ _).inv ≫ biprod.inr) ((β_ _ _).inv ≫ biprod.inl) }

/-- Pairs are braided summand by summand. -/
instance braided : BraidedCategory (SquareZero C) where
  braiding := braidingIso
  braiding_naturality_right x {y z} f := by
    refine hom_ext (by simp) (biprod.hom_ext' _ _ ?_ ?_) <;> simp
  braiding_naturality_left f z := by
    refine hom_ext (by simp) (biprod.hom_ext' _ _ ?_ ?_) <;> simp
  hexagon_forward x y z := by
    refine hom_ext (BraidedCategory.hexagon_forward _ _ _) (biprod.hom_ext' _ _ ?_ ?_)
    · simp
    · refine whiskerRight_biprod_ext _ ?_ ?_ <;> simp
  hexagon_reverse x y z := by
    refine hom_ext (BraidedCategory.hexagon_reverse _ _ _) (biprod.hom_ext' _ _ ?_ ?_)
    · refine whiskerLeft_biprod_ext _ ?_ ?_ <;> simp
    · simp

end Braided

end SquareZero

end BraidedDualizability.BrTensModel.Duals

end
