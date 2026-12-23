import Canon.Published2.ModuleCategory.InternalCoHom.Dual

/-!
# Tests for internal co-Homs and duals
-/

namespace Published2.InternalCoHom.DualTests

open CategoryTheory MonoidalCategory

section Right

open MonoidalRightAction

universe v₁ u₁ v₂ u₂

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] {M : Type u₂} [Category.{v₂} M]
  [MonoidalRightAction B M]

/-- The coevaluation of `b ⊗ ⟨X, Y⟩` as an internal co-Hom `⟨X ⊙ᵣ b', Y⟩` is that of `⟨X, Y⟩`,
followed by the coevaluation `𝟙_ B ⟶ b' ⊗ b`. -/
theorem coev_tensorLeft {X Y : M} (h : InternalCoHom B X Y) (b b' : B) [ExactPairing b' b] :
    (h.tensorLeft b b').coev = h.coev ≫
      X ⊴ᵣ ((λ_ h.obj).inv ≫ η_ b' b ▷ h.obj ≫ (α_ b' b h.obj).hom) ≫
        (αᵣ X b' (b ⊗ h.obj)).hom := by
  change h.homEquiv _ ((λ_ h.obj).inv ≫ η_ b' b ▷ h.obj ≫ (α_ b' b h.obj).hom ≫ b' ◁ 𝟙 _) ≫
    (αᵣ X b' (b ⊗ h.obj)).hom = _
  rw [h.homEquiv_eq, MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.assoc]

/-- The isomorphism `⟨X ⊙ᵣ b', Y⟩ ≅ b ⊗ ⟨X, Y⟩` is natural in `X` and `Y`. -/
theorem map_tensorLeftIso {X X₁ Y Y₁ : M} (f : X ⟶ X₁) (g : Y ⟶ Y₁) (b b' : B) [ExactPairing b' b]
    (h : InternalCoHom B X₁ Y) (h' : InternalCoHom B (X₁ ⊙ᵣ b') Y) (h₁ : InternalCoHom B X Y₁)
    (h₁' : InternalCoHom B (X ⊙ᵣ b') Y₁) :
    map h' h₁' (f ⊵ᵣ b') g ≫ (h₁.tensorLeftIso b h₁').hom =
      (h.tensorLeftIso b h').hom ≫ b ◁ map h h₁ f g := by
  have key : b ◁ map h h₁ f g = map (h.tensorLeft b b') (h₁.tensorLeft b b') (f ⊵ᵣ b') g := by
    refine (h.tensorLeft b b').hom_ext (Eq.trans ?_ (coev_map (h.tensorLeft b b')
      (h₁.tensorLeft b b') (f ⊵ᵣ b') g).symm)
    rw [coev_tensorLeft, coev_tensorLeft]
    change (h.coev ≫ X₁ ⊴ᵣ _ ≫ (αᵣ X₁ b' (b ⊗ h.obj)).hom) ≫ (X₁ ⊙ᵣ b') ⊴ᵣ b ◁ map h h₁ f g =
      g ≫ (h₁.coev ≫ X ⊴ᵣ _ ≫ (αᵣ X b' (b ⊗ h₁.obj)).hom) ≫ (f ⊵ᵣ b') ⊵ᵣ (b ⊗ h₁.obj)
    have e₁ : (αᵣ X₁ b' (b ⊗ h.obj)).hom ≫ (X₁ ⊙ᵣ b') ⊴ᵣ b ◁ map h h₁ f g =
        X₁ ⊴ᵣ (b' ◁ b ◁ map h h₁ f g) ≫ (αᵣ X₁ b' (b ⊗ h₁.obj)).hom := by
      rw [whiskerRight_actionHomLeft]
      simp
    have e₂ : ((λ_ h.obj).inv ≫ η_ b' b ▷ h.obj ≫ (α_ b' b h.obj).hom) ≫ b' ◁ b ◁ map h h₁ f g =
        map h h₁ f g ≫ (λ_ h₁.obj).inv ≫ η_ b' b ▷ h₁.obj ≫ (α_ b' b h₁.obj).hom := by
      rw [Category.assoc, Category.assoc, ← associator_naturality_right, ← whisker_exchange_assoc,
        ← leftUnitor_inv_naturality_assoc]
    have e₃ : (αᵣ X b' (b ⊗ h₁.obj)).hom ≫ (f ⊵ᵣ b') ⊵ᵣ (b ⊗ h₁.obj) =
        f ⊵ᵣ (b' ⊗ b ⊗ h₁.obj) ≫ (αᵣ X₁ b' (b ⊗ h₁.obj)).hom := by
      rw [actionHomLeft_tensor f b' (b ⊗ h₁.obj), Category.assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    rw [Category.assoc, Category.assoc, e₁, ← actionHomRight_comp_assoc, e₂,
      actionHomRight_comp_assoc, coev_map_assoc, Category.assoc, Category.assoc, e₃,
      ← action_exchange_assoc]
  exact (map_comp_map _ _ _ _ _ _ _).trans (Eq.trans (by simp)
    ((congrArg ((h.tensorLeftIso b h').hom ≫ ·) key).trans (map_comp_map _ _ _ _ _ _ _)).symm)

/-- Example. Let `X` have a dual `X'` in a monoidal category that acts on itself, and let `X' ⊗ Y`
be given as `⟨X, Y⟩` by the bijections between the morphisms `X' ⊗ Y ⟶ Z` and `Y ⟶ X ⊗ Z`. Then
`⟨X ⊗ b', Y⟩` is isomorphic to `b ⊗ X' ⊗ Y`. -/
theorem nonempty_iso_tensor (X X' Y b b' : B) [ExactPairing X X'] [ExactPairing b' b]
    (h : InternalCoHom B (X ⊗ b') Y) : Nonempty (h.obj ≅ b ⊗ X' ⊗ Y) :=
  ⟨tensorLeftIso (X := X) (ofAdjunction (tensorLeftAdjunction X X') Y) b h⟩

end Right

section Bimodule

open MonoidalLeftAction MonoidalRightAction TensorCat.BimoduleCategory

universe v u

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {B : Type u} [Category.{v} B]
  [MonoidalCategory B] {M : Type u} [Category.{v} M] [MonoidalLeftAction A M]
  [MonoidalRightAction B M] [TensorCat.BimoduleCategory A B M]

/-- The coevaluation of `⟨X, a ⊙ₗ Y⟩` as an internal co-Hom `⟨a' ⊙ₗ X, Y⟩` is the coevaluation
`𝟙_ A ⟶ a' ⊗ a`, followed by that of `⟨X, a ⊙ₗ Y⟩`. -/
theorem coev_actLeft {X Y : M} {a : A} (h : InternalCoHom B X (a ⊙ₗ Y)) (a' : A)
    [ExactPairing a' a] :
    (h.actLeft a').coev = ((λₗ Y).inv ≫ η_ a' a ⊵ₗ Y ≫ (αₗ a' a Y).hom) ≫ a' ⊴ₗ h.coev ≫
      (middleAssocIso a' X h.obj).inv :=
  Category.assoc _ _ _

/-- The isomorphism `⟨a' ⊙ₗ X, Y⟩ ≅ ⟨X, a ⊙ₗ Y⟩` is natural in `X` and `Y`. -/
theorem map_actLeftIso {X X₁ Y Y₁ : M} (f : X ⟶ X₁) (g : Y ⟶ Y₁) {a a' : A} [ExactPairing a' a]
    (h : InternalCoHom B (a' ⊙ₗ X₁) Y) (h' : InternalCoHom B X₁ (a ⊙ₗ Y))
    (h₁ : InternalCoHom B (a' ⊙ₗ X) Y₁) (h₁' : InternalCoHom B X (a ⊙ₗ Y₁)) :
    map h h₁ (a' ⊴ₗ f) g ≫ (actLeftIso h₁ h₁').hom =
      (actLeftIso h h').hom ≫ map h' h₁' f (a ⊴ₗ g) := by
  have key : map h' h₁' f (a ⊴ₗ g) = map (h'.actLeft a') (h₁'.actLeft a') (a' ⊴ₗ f) g := by
    refine (h'.actLeft a').hom_ext (Eq.trans ?_ (coev_map (h'.actLeft a') (h₁'.actLeft a')
      (a' ⊴ₗ f) g).symm)
    rw [coev_actLeft, coev_actLeft]
    change (_ ≫ _ ≫ (middleAssocIso a' X₁ h'.obj).inv) ≫ (a' ⊙ₗ X₁) ⊴ᵣ map h' h₁' f (a ⊴ₗ g) =
      g ≫ (_ ≫ _ ≫ (middleAssocIso a' X h₁'.obj).inv) ≫ (a' ⊴ₗ f) ⊵ᵣ h₁'.obj
    have e₁ : (middleAssocIso a' X₁ h'.obj).inv ≫ (a' ⊙ₗ X₁) ⊴ᵣ map h' h₁' f (a ⊴ₗ g) =
        a' ⊴ₗ X₁ ⊴ᵣ map h' h₁' f (a ⊴ₗ g) ≫ (middleAssocIso a' X₁ h₁'.obj).inv := by
      rw [Iso.eq_comp_inv, Category.assoc, Iso.inv_comp_eq]
      simpa using middleAssocIso_hom_naturality (𝟙 a') (𝟙 X₁) (map h' h₁' f (a ⊴ₗ g))
    have e₂ : (middleAssocIso a' X h₁'.obj).inv ≫ (a' ⊴ₗ f) ⊵ᵣ h₁'.obj =
        a' ⊴ₗ (f ⊵ᵣ h₁'.obj) ≫ (middleAssocIso a' X₁ h₁'.obj).inv := by
      rw [Iso.eq_comp_inv, Category.assoc, Iso.inv_comp_eq]
      simpa using middleAssocIso_hom_naturality (𝟙 a') f (𝟙 h₁'.obj)
    have e₃ := (PrTensorLemmas.actionLeftAdjunction (N := M) a' a).unit.naturality g
    change g ≫ ((λₗ Y₁).inv ≫ η_ a' a ⊵ₗ Y₁ ≫ (αₗ a' a Y₁).hom) =
      ((λₗ Y).inv ≫ η_ a' a ⊵ₗ Y ≫ (αₗ a' a Y).hom) ≫ a' ⊴ₗ a ⊴ₗ g at e₃
    have e₄ := congrArg (a' ⊴ₗ ·) (coev_map h' h₁' f (a ⊴ₗ g))
    simp only [MonoidalLeftAction.actionHomRight_comp] at e₄
    simp only [Category.assoc] at e₃ ⊢
    rw [e₁, e₂, reassoc_of% e₃, reassoc_of% e₄]
  exact (map_comp_map _ _ _ _ _ _ _).trans (Eq.trans (by simp)
    ((congrArg ((actLeftIso h h').hom ≫ ·) key).trans (map_comp_map _ _ _ _ _ _ _)).symm)

end Bimodule

end Published2.InternalCoHom.DualTests
