import Canon.CategoryTheory.Bicategory.Transformation
import Canon.Lemmas.Links3.TensorCat.BimoduleCoherence

/-!
# The collage of a bimodule category

The collage, or cograph, of a bimodule category `M` over two monoidal categories `C` and `D` is a
bicategory with two objects. It is glued from the three categories: `C` and `D` are the
endomorphisms of the two objects, `M` consists of the 1-morphisms from the first object to the
second, and there are no 1-morphisms back.

## Main definitions

* `Published3.BimoduleCollage C D M`: the collage, a bicategory.
-/

universe v u

namespace Published3

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction TensorCat

namespace BimoduleCollage

variable (C D M : Type u)

/-- The 1-morphisms of the collage between its two objects `false` and `true`. -/
def Hom : Bool → Bool → Type u
  | false, false => C
  | false, true => M
  | true, false => PEmpty
  | true, true => D

variable {C D M} [Category.{v} C] [MonoidalCategory C] [Category.{v} D] [MonoidalCategory D]
  [Category.{v} M]

/-- The categories of 1-morphisms of the collage. -/
instance : (a b : Bool) → Category.{v} (Hom C D M a b)
  | false, false => inferInstanceAs (Category C)
  | false, true => inferInstanceAs (Category M)
  | true, false =>
    { Hom := fun x => x.elim
      id := fun x => x.elim
      comp := fun {x} => x.elim
      id_comp := fun {x} => x.elim
      comp_id := fun {x} => x.elim
      assoc := fun {x} => x.elim }
  | true, true => inferInstanceAs (Category D)

variable [MonoidalLeftAction C M] [MonoidalRightAction D M]

/-- The identities of the collage are the unit objects. -/
def id : (a : Bool) → Hom C D M a a
  | false => (𝟙_ C : C)
  | true => (𝟙_ D : D)

/-- The composition of 1-morphisms of the collage: tensor products and actions. -/
def comp : {a b c : Bool} → Hom C D M a b → Hom C D M b c → Hom C D M a c
  | false, false, false => fun (x y : C) => (x ⊗ y : C)
  | false, false, true => fun (x : C) (m : M) => (x ⊙ₗ m : M)
  | false, true, true => fun (m : M) (y : D) => (m ⊙ᵣ y : M)
  | true, true, true => fun (x y : D) => (x ⊗ y : D)
  | _, true, false => fun _ x => x.elim
  | true, false, _ => fun x _ => x.elim

/-- Composition with a 1-morphism on the left. -/
def whiskerLeft : {a b c : Bool} → (f : Hom C D M a b) → {g h : Hom C D M b c} → (g ⟶ h) →
    (comp f g ⟶ comp f h)
  | false, false, false => fun (x : C) {y z : C} (η : y ⟶ z) => (x ◁ η : x ⊗ y ⟶ x ⊗ z)
  | false, false, true => fun (x : C) {m n : M} (η : m ⟶ n) => (x ⊴ₗ η : x ⊙ₗ m ⟶ x ⊙ₗ n)
  | false, true, true => fun (m : M) {y z : D} (η : y ⟶ z) => (m ⊴ᵣ η : m ⊙ᵣ y ⟶ m ⊙ᵣ z)
  | true, true, true => fun (x : D) {y z : D} (η : y ⟶ z) => (x ◁ η : x ⊗ y ⟶ x ⊗ z)
  | _, true, false => fun _ {x} => x.elim
  | true, false, _ => fun x => x.elim

/-- Composition with a 1-morphism on the right. -/
def whiskerRight : {a b c : Bool} → (f g : Hom C D M a b) → (f ⟶ g) → (h : Hom C D M b c) →
    (comp f h ⟶ comp g h)
  | false, false, false => fun (x y : C) (η : x ⟶ y) (z : C) => (η ▷ z : x ⊗ z ⟶ y ⊗ z)
  | false, false, true => fun (x y : C) (η : x ⟶ y) (m : M) => (η ⊵ₗ m : x ⊙ₗ m ⟶ y ⊙ₗ m)
  | false, true, true => fun (m n : M) (η : m ⟶ n) (y : D) => (η ⊵ᵣ y : m ⊙ᵣ y ⟶ n ⊙ᵣ y)
  | true, true, true => fun (x y : D) (η : x ⟶ y) (z : D) => (η ▷ z : x ⊗ z ⟶ y ⊗ z)
  | _, true, false => fun _ _ _ x => x.elim
  | true, false, _ => fun x _ _ _ => x.elim

variable [BimoduleCategory C D M]

/-- The associators of the collage. -/
def associator : {a b c d : Bool} → (f : Hom C D M a b) → (g : Hom C D M b c) →
    (h : Hom C D M c d) → (comp (comp f g) h ≅ comp f (comp g h))
  | false, false, false, false => fun (x y z : C) => (α_ x y z : (x ⊗ y) ⊗ z ≅ x ⊗ y ⊗ z)
  | false, false, false, true => fun (x y : C) (m : M) =>
    (αₗ x y m : (x ⊗ y) ⊙ₗ m ≅ x ⊙ₗ y ⊙ₗ m)
  | false, false, true, true => fun (x : C) (m : M) (y : D) =>
    (BimoduleCategory.middleAssocIso x m y : (x ⊙ₗ m) ⊙ᵣ y ≅ x ⊙ₗ (m ⊙ᵣ y))
  | false, true, true, true => fun (m : M) (x y : D) =>
    ((αᵣ m x y).symm : (m ⊙ᵣ x) ⊙ᵣ y ≅ m ⊙ᵣ (x ⊗ y))
  | true, true, true, true => fun (x y z : D) => (α_ x y z : (x ⊗ y) ⊗ z ≅ x ⊗ y ⊗ z)
  | _, _, true, false => fun _ _ x => x.elim
  | _, true, false, _ => fun _ x => x.elim
  | true, false, _, _ => fun x => x.elim

/-- The left unitors of the collage. -/
def leftUnitor : {a b : Bool} → (f : Hom C D M a b) → (comp (id a) f ≅ f)
  | false, false => fun (x : C) => (λ_ x : 𝟙_ C ⊗ x ≅ x)
  | false, true => fun (m : M) => (λₗ m : 𝟙_ C ⊙ₗ m ≅ m)
  | true, true => fun (x : D) => (λ_ x : 𝟙_ D ⊗ x ≅ x)
  | true, false => fun x => x.elim

/-- The right unitors of the collage. -/
def rightUnitor : {a b : Bool} → (f : Hom C D M a b) → (comp f (id b) ≅ f)
  | false, false => fun (x : C) => (ρ_ x : x ⊗ 𝟙_ C ≅ x)
  | false, true => fun (m : M) => (ρᵣ m : m ⊙ᵣ 𝟙_ D ≅ m)
  | true, true => fun (x : D) => (ρ_ x : x ⊗ 𝟙_ D ≅ x)
  | true, false => fun x => x.elim

end BimoduleCollage

/-- The **collage** of a bimodule category `M` over the monoidal categories `C`, on the left, and
`D`, on the right: the bicategory with two objects, `false` and `true`, whose endomorphism
categories are `C` and `D`. The category of 1-morphisms from `false` to `true` is `M`, and there
are no 1-morphisms from `true` to `false`. Composition is given by the tensor products of `C` and
`D` and by the two actions on `M`, and the associators and unitors are those of the bimodule
category.

See more: standard notion (the collage, or cograph, of a module; Street, Fibrations in bicategories) -/
def BimoduleCollage (C D M : Type u) [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
    [MonoidalCategory D] [Category.{v} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [BimoduleCategory C D M] : Bicat.{v, u, 0} where
  α := Bool
  str :=
    { Hom := BimoduleCollage.Hom C D M
      id := BimoduleCollage.id
      comp := BimoduleCollage.comp
      whiskerLeft := BimoduleCollage.whiskerLeft
      whiskerRight := BimoduleCollage.whiskerRight _ _
      associator := BimoduleCollage.associator (C := C) (D := D) (M := M)
      leftUnitor := BimoduleCollage.leftUnitor
      rightUnitor := BimoduleCollage.rightUnitor
      whiskerLeft_id {a b c} f g := by
        cases a <;> cases b <;> cases c <;> first | exact f.elim | exact g.elim | skip
        · exact MonoidalCategory.whiskerLeft_id (C := C) f g
        · exact MonoidalLeftAction.actionHomRight_id (C := C) (D := M) f g
        · exact MonoidalRightAction.actionHomRight_id (C := D) (D := M) g f
        · exact MonoidalCategory.whiskerLeft_id (C := D) f g
      whiskerLeft_comp {a b c} f g h i η θ := by
        cases a <;> cases b <;> cases c <;> first | exact f.elim | exact g.elim | skip
        · exact MonoidalCategory.whiskerLeft_comp (C := C) f η θ
        · exact MonoidalLeftAction.actionHomRight_comp (C := C) (D := M) f η θ
        · exact MonoidalRightAction.actionHomRight_comp (C := D) (D := M) f η θ
        · exact MonoidalCategory.whiskerLeft_comp (C := D) f η θ
      id_whiskerLeft {a b} f g η := by
        cases a <;> cases b <;> first | exact f.elim | skip
        · exact MonoidalCategory.id_whiskerLeft (C := C) η
        · exact MonoidalLeftAction.unit_actionHomRight (C := C) (D := M) η
        · exact MonoidalCategory.id_whiskerLeft (C := D) η
      comp_whiskerLeft {a b c d} f g h h' η := by
        cases a <;> cases b <;> cases c <;> cases d <;>
          first | exact f.elim | exact g.elim | exact h.elim | skip
        · exact MonoidalCategory.tensor_whiskerLeft (C := C) f g η
        · exact MonoidalLeftAction.tensor_actionHomRight (C := C) (D := M) f g η
        · exact Links3.BimoduleCoherence.actionObj_actionHomRight (C := C) (D := D) (M := M) f g η
        · exact MonoidalRightAction.action_actionHomRight (C := D) (D := M) f g η
        · exact MonoidalCategory.tensor_whiskerLeft (C := D) f g η
      id_whiskerRight {a b c} f g := by
        cases a <;> cases b <;> cases c <;> first | exact f.elim | exact g.elim | skip
        · exact MonoidalCategory.id_whiskerRight (C := C) f g
        · exact MonoidalLeftAction.id_actionHomLeft (C := C) (D := M) f g
        · exact MonoidalRightAction.id_actionHomLeft (C := D) (D := M) g f
        · exact MonoidalCategory.id_whiskerRight (C := D) f g
      comp_whiskerRight {a b c} f g h η θ i := by
        cases a <;> cases b <;> cases c <;> first | exact f.elim | exact i.elim | skip
        · exact MonoidalCategory.comp_whiskerRight (C := C) η θ i
        · exact MonoidalLeftAction.comp_actionHomLeft (C := C) (D := M) η θ i
        · exact MonoidalRightAction.comp_actionHomLeft (C := D) (D := M) η θ i
        · exact MonoidalCategory.comp_whiskerRight (C := D) η θ i
      whiskerRight_id {a b} f g η := by
        cases a <;> cases b <;> first | exact f.elim | skip
        · exact MonoidalCategory.whiskerRight_id (C := C) η
        · exact MonoidalRightAction.unit_actionHomRight (C := D) (D := M) η
        · exact MonoidalCategory.whiskerRight_id (C := D) η
      whiskerRight_comp {a b c d} f f' η g h := by
        cases a <;> cases b <;> cases c <;> cases d <;>
          first | exact f.elim | exact g.elim | exact h.elim | skip
        · exact MonoidalCategory.whiskerRight_tensor (C := C) η g h
        · exact MonoidalLeftAction.actionHomLeft_action (C := C) (D := M) η g h
        · exact Links3.BimoduleCoherence.actionHomLeft_actionObj (C := C) (D := D) (M := M) η g h
        · exact MonoidalRightAction.actionHomLeft_tensor (C := D) (D := M) η g h
        · exact MonoidalCategory.whiskerRight_tensor (C := D) η g h
      whisker_assoc {a b c d} f g g' η h := by
        cases a <;> cases b <;> cases c <;> cases d <;>
          first | exact f.elim | exact g.elim | exact h.elim | skip
        · exact MonoidalCategory.whisker_assoc (C := C) f η h
        · exact MonoidalLeftAction.whiskerLeft_actionHomLeft (C := C) (D := M) f η h
        · exact Links3.BimoduleCoherence.actionHomRight_actionHomLeft (C := C) (D := D) (M := M) f η h
        · exact Links3.BimoduleCoherence.actionHomRight_actionHomLeft_tensor (D := D) (M := M) f η h
        · exact MonoidalCategory.whisker_assoc (C := D) f η h
      whisker_exchange {a b c} f g h i η θ := by
        cases a <;> cases b <;> cases c <;> first | exact f.elim | exact h.elim | skip
        · exact MonoidalCategory.whisker_exchange (C := C) η θ
        · exact MonoidalLeftAction.action_exchange (C := C) (D := M) η θ
        · exact MonoidalRightAction.action_exchange (C := D) (D := M) η θ
        · exact MonoidalCategory.whisker_exchange (C := D) η θ
      pentagon {a b c d e} f g h i := by
        cases a <;> cases b <;> cases c <;> cases d <;> cases e <;>
          first | exact f.elim | exact g.elim | exact h.elim | exact i.elim | skip
        · exact MonoidalCategory.pentagon (C := C) f g h i
        · exact MonoidalLeftAction.associator_actionHom (C := C) (D := M) f g h i
        · exact BimoduleCategory.pentagon_left (C := C) (D := D) (M := M) f g h i
        · exact Links3.BimoduleCoherence.pentagon_inv (C := C) (D := D) (M := M) f g h i
        · exact Links3.BimoduleCoherence.actionHom_associator_inv (D := D) (M := M) f g h i
        · exact MonoidalCategory.pentagon (C := D) f g h i
      triangle {a b c} f g := by
        cases a <;> cases b <;> cases c <;> first | exact f.elim | exact g.elim | skip
        · exact MonoidalCategory.triangle (C := C) f g
        · exact (MonoidalLeftAction.rightUnitor_actionHom (C := C) (D := M) f g).symm
        · exact Links3.BimoduleCoherence.triangle_inv (D := D) (M := M) f g
        · exact MonoidalCategory.triangle (C := D) f g }

end Published3
