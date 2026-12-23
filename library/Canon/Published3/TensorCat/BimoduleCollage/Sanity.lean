import Canon.Published3.TensorCat.BimoduleCollage
import Canon.Published3.TensorCat.HomBimodule
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for the collage of a bimodule category

* The 1-morphisms of the collage, how they compose, and the bimodule category that they form, which
  is the given one.
* Conversely the collage of the 1-morphisms from `a` to `b` in a bicategory `B` maps to `B` by a
  pseudofunctor that changes neither 1-morphisms nor 2-morphisms.
* In the collage of the category of types over itself the composite of finite types with `k`, `l`
  and `m` elements has `k l m` elements.
-/

namespace Published3.BimoduleCollage

open CategoryTheory TensorCat

universe v u

section bimodule

open MonoidalCategory MonoidalLeftAction MonoidalRightAction

variable (C D M : Type u) [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D] [Category.{v} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [BimoduleCategory C D M]

/-- The first object. -/
def source : BimoduleCollage C D M := false

/-- The second object. -/
def target : BimoduleCollage C D M := true

/-- There are no other objects. -/
theorem eq_source_or_eq_target (x : BimoduleCollage C D M) : x = source C D M ∨ x = target C D M :=
  match x with
  | false => .inl rfl
  | true => .inr rfl

/-- The endomorphisms of the first object are the objects of `C`. -/
theorem hom_source_source : (source C D M ⟶ source C D M) = C := rfl

/-- The 1-morphisms from the first object to the second are the objects of `M`. -/
theorem hom_source_target : (source C D M ⟶ target C D M) = M := rfl

/-- The endomorphisms of the second object are the objects of `D`. -/
theorem hom_target_target : (target C D M ⟶ target C D M) = D := rfl

/-- There are no 1-morphisms back. -/
theorem isEmpty_hom : IsEmpty (target C D M ⟶ source C D M) :=
  inferInstanceAs (IsEmpty PEmpty)

variable {C D M}

/-- An object of `C` as an endomorphism of the first object. -/
def ofLeft (x : C) : source C D M ⟶ source C D M := x

/-- An object of `M` as a 1-morphism from the first object to the second. -/
def ofMiddle (m : M) : source C D M ⟶ target C D M := m

/-- An object of `D` as an endomorphism of the second object. -/
def ofRight (y : D) : target C D M ⟶ target C D M := y

/-- The endomorphisms of the first object compose by the tensor product of `C`. -/
theorem ofLeft_comp_ofLeft (x y : C) :
    (ofLeft x ≫ ofLeft y : source C D M ⟶ source C D M) = ofLeft (x ⊗ y) := rfl

/-- Composition from the left is the action of `C`. -/
theorem ofLeft_comp_ofMiddle (x : C) (m : M) :
    (ofLeft x ≫ ofMiddle m : source C D M ⟶ target C D M) = ofMiddle (x ⊙ₗ m) := rfl

/-- Composition from the right is the action of `D`. -/
theorem ofMiddle_comp_ofRight (m : M) (y : D) :
    (ofMiddle m ≫ ofRight y : source C D M ⟶ target C D M) = ofMiddle (m ⊙ᵣ y) := rfl

/-- The endomorphisms of the second object compose by the tensor product of `D`. -/
theorem ofRight_comp_ofRight (x y : D) :
    (ofRight x ≫ ofRight y : target C D M ⟶ target C D M) = ofRight (x ⊗ y) := rfl

/-- The 1-morphisms from the first object to the second form the given bimodule category: the middle
associator is the given one. -/
theorem middleAssocIso_hom (x : C) (m : M) (y : D) :
    (homBimodule (source C D M) (target C D M)).middleAssocIso (ofLeft x) (ofMiddle m) (ofRight y) = BimoduleCategory.middleAssocIso x m y := rfl

/-- In the collage of the category of types over itself 1-morphisms compose by products: the
composite of three finite types has as many elements as their product. -/
theorem card_comp (X Y Z : Type) :
    Nat.card ((ofLeft X ≫ ofMiddle Y) ≫ ofRight Z : source Type Type Type ⟶ target Type Type Type) =
      Nat.card X * Nat.card Y * Nat.card Z :=
  (Nat.card_prod (X × Y) Z).trans (congrArg (· * _) (Nat.card_prod X Y))

end bimodule

section bicategory

open Bicategory

universe w

variable {B : Type w} [Bicategory.{v, u} B] (a b : B)

attribute [local instance] homLeftAction homRightAction homBimodule

/-- The objects of the collage of the 1-morphisms from `a` to `b`, in `B`. -/
def homObj : BimoduleCollage (a ⟶ a) (b ⟶ b) (a ⟶ b) → B
  | false => a
  | true => b

variable {a b}

/-- The 1-morphisms of that collage, in `B`. -/
def homMap : {x y : BimoduleCollage (a ⟶ a) (b ⟶ b) (a ⟶ b)} → (x ⟶ y) →
    (homObj a b x ⟶ homObj a b y)
  | false, false => fun f => f
  | false, true => fun f => f
  | true, true => fun f => f
  | true, false => fun f => f.elim

/-- The 2-morphisms of that collage, in `B`. -/
def homMap₂ : {x y : BimoduleCollage (a ⟶ a) (b ⟶ b) (a ⟶ b)} → (f g : x ⟶ y) → (f ⟶ g) →
    (homMap f ⟶ homMap g)
  | false, false => fun _ _ η => η
  | false, true => fun _ _ η => η
  | true, true => fun _ _ η => η
  | true, false => fun f _ _ => f.elim

/-- The composites of that collage are those of `B`. -/
def homMapComp : {x y z : BimoduleCollage (a ⟶ a) (b ⟶ b) (a ⟶ b)} → (f : x ⟶ y) → (g : y ⟶ z) →
    (homMap (f ≫ g) ≅ homMap f ≫ homMap g)
  | false, false, false => fun f g => Iso.refl (homMap f ≫ homMap g)
  | false, false, true => fun f g => Iso.refl (homMap f ≫ homMap g)
  | false, true, true => fun f g => Iso.refl (homMap f ≫ homMap g)
  | true, true, true => fun f g => Iso.refl (homMap f ≫ homMap g)
  | _, true, false => fun _ g => g.elim
  | true, false, _ => fun f _ => f.elim

/-- The associators of that collage are those of `B`. -/
theorem associator_aux {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (α_ f g h).hom = 𝟙 ((f ≫ g) ≫ h) ≫ 𝟙 (f ≫ g) ▷ h ≫ (α_ f g h).hom ≫ f ◁ 𝟙 (g ≫ h) ≫
      𝟙 (f ≫ g ≫ h) := by
  simp

/-- The left unitors of that collage are those of `B`. -/
theorem leftUnitor_aux {a b : B} (f : a ⟶ b) :
    (λ_ f).hom = 𝟙 (𝟙 a ≫ f) ≫ 𝟙 (𝟙 a) ▷ f ≫ (λ_ f).hom := by
  simp

/-- The right unitors of that collage are those of `B`. -/
theorem rightUnitor_aux {a b : B} (f : a ⟶ b) :
    (ρ_ f).hom = 𝟙 (f ≫ 𝟙 b) ≫ f ◁ 𝟙 (𝟙 b) ≫ (ρ_ f).hom := by
  simp

variable (a b)

/-- The collage of the bimodule category of the 1-morphisms from `a` to `b` maps to the bicategory.
-/
def ofHom : BimoduleCollage (a ⟶ a) (b ⟶ b) (a ⟶ b) ⥤ᵖ B where
  obj := homObj a b
  map := homMap
  map₂ := homMap₂ _ _
  map₂_id {x y} f := by
    cases x <;> cases y <;> first | exact f.elim | rfl
  map₂_comp {x y} f g h η θ := by
    cases x <;> cases y <;> first | exact f.elim | rfl
  mapId := fun
    | false => Iso.refl (𝟙 a)
    | true => Iso.refl (𝟙 b)
  mapComp := homMapComp
  map₂_whisker_left {x y z} f g h η := by
    cases x <;> cases y <;> cases z <;> first
      | exact f.elim
      | exact g.elim
      | exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  map₂_whisker_right {x y z} f g η h := by
    cases x <;> cases y <;> cases z <;> first
      | exact f.elim
      | exact h.elim
      | exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  map₂_associator {x y z t} f g h := by
    cases x <;> cases y <;> cases z <;> cases t <;>
      first | exact f.elim | exact g.elim | exact h.elim | skip
    · exact associator_aux (a := a) (b := a) (c := a) (d := a) f g h
    · exact associator_aux (a := a) (b := a) (c := a) (d := b) f g h
    · exact associator_aux (a := a) (b := a) (c := b) (d := b) f g h
    · exact associator_aux (a := a) (b := b) (c := b) (d := b) f g h
    · exact associator_aux (a := b) (b := b) (c := b) (d := b) f g h
  map₂_left_unitor {x y} f := by
    cases x <;> cases y <;> first | exact f.elim | skip
    · exact leftUnitor_aux (a := a) (b := a) f
    · exact leftUnitor_aux (a := a) (b := b) f
    · exact leftUnitor_aux (a := b) (b := b) f
  map₂_right_unitor {x y} f := by
    cases x <;> cases y <;> first | exact f.elim | skip
    · exact rightUnitor_aux (a := a) (b := a) f
    · exact rightUnitor_aux (a := a) (b := b) f
    · exact rightUnitor_aux (a := b) (b := b) f

/-- On the 1-morphisms from the first object to the second the pseudofunctor is bijective, and so it
is on their 2-morphisms. -/
theorem bijective_ofHom :
    (Function.Bijective fun f : source (a ⟶ a) (b ⟶ b) (a ⟶ b) ⟶ target _ _ _ =>
      (ofHom a b).map f) ∧
    ∀ f g : source (a ⟶ a) (b ⟶ b) (a ⟶ b) ⟶ target _ _ _,
      Function.Bijective fun η : f ⟶ g => (ofHom a b).map₂ η :=
  ⟨Function.bijective_id, fun _ _ => Function.bijective_id⟩

end bicategory

end Published3.BimoduleCollage
