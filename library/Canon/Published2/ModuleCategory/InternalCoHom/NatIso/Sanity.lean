/-
Tests for the notion of `Canon.Published2.ModuleCategory.InternalCoHom.NatIso`.
-/
import Canon.Published2.ModuleCategory.InternalCoHom.NatIso
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Tests for the naturality of internal co-Homs in the first object

* The components of the isomorphism are the corepresenting bijections: a morphism `⟨X, Y⟩ ⟶ Z` is
  composed with the coevaluation. This determines the isomorphism.
* It is natural in `Y` and `Z` also.
* In a monoidal category with duals acting on itself, where `⟨X, Y⟩` is the tensor product of the
  dual of `X` with `Y`, it is the bijection between the morphisms `X' ⊗ Y ⟶ Z` and `Y ⟶ X ⊗ Z`.
-/

namespace Published2.InternalCoHomNatIsoSanity

open CategoryTheory MonoidalCategory MonoidalRightAction Opposite InternalCoHom

universe v u₁ u₂

section General

variable {B : Type u₁} [Category.{v} B] [MonoidalCategory B] {M : Type u₂} [Category.{v} M]
  [MonoidalRightAction B M]

/-- The isomorphism carries a morphism `⟨X, Y⟩ ⟶ Z` to its composite with the coevaluation. -/
theorem homNatIso_hom_app (h : ∀ X Y : M, InternalCoHom B X Y) (X Y : M) {Z : B}
    (f : (h X Y).obj ⟶ Z) : (homNatIso h Y Z).hom.app X f = (h X Y).coev ≫ X ⊴ᵣ f :=
  homEquiv_eq (h X Y) f

/-- The inverse carries a morphism `Y ⟶ X ⊙ᵣ Z` to the morphism `⟨X, Y⟩ ⟶ Z` through which it
factors. -/
theorem coev_comp_homNatIso_inv_app (h : ∀ X Y : M, InternalCoHom B X Y) (X Y : M) {Z : B}
    (f : Y ⟶ X ⊙ᵣ Z) :
    (h X Y).coev ≫ X ⊴ᵣ (show (h X Y).obj ⟶ Z from (homNatIso h Y Z).inv.app X f) = f :=
  coev_comp_homEquiv_symm (h X Y) f

/-- Naturality in the first object: for `g : X ⟶ X'` the morphism `⟨X', Y⟩ ⟶ ⟨X, Y⟩ ⟶ Z` is carried
to the value on `⟨X, Y⟩ ⟶ Z`, followed by the action of `g`. -/
theorem homNatIso_naturality (h : ∀ X Y : M, InternalCoHom B X Y) {X X' : M} (g : X ⟶ X') (Y : M)
    {Z : B} (f : (h X Y).obj ⟶ Z) :
    (homNatIso h Y Z).hom.app X' (map (h X' Y) (h X Y) g (𝟙 Y) ≫ f) =
      (show Y ⟶ X ⊙ᵣ Z from (homNatIso h Y Z).hom.app X f) ≫ g ⊵ᵣ Z :=
  homEquiv_map_comp (h X' Y) (h X Y) g f

/-- Naturality in the other two objects. -/
theorem homNatIso_map_comp (h : ∀ X Y : M, InternalCoHom B X Y) (X : M) {Y Y' : M} (g : Y ⟶ Y')
    {Z Z' : B} (f : (h X Y').obj ⟶ Z) (k : Z ⟶ Z') :
    (homNatIso h Y Z').hom.app X (map (h X Y) (h X Y') (𝟙 X) g ≫ f ≫ k) =
      g ≫ (show Y' ⟶ X ⊙ᵣ Z from (homNatIso h Y' Z).hom.app X f) ≫ X ⊴ᵣ k := by
  have e : (h X Y).coev ≫ X ⊴ᵣ (map (h X Y) (h X Y') (𝟙 X) g ≫ f ≫ k) =
      g ≫ ((h X Y').coev ≫ X ⊴ᵣ f) ≫ X ⊴ᵣ k := by simp
  exact (homNatIso_hom_app h X Y _).trans (e.trans
    (congrArg (fun t : Y' ⟶ X ⊙ᵣ Z => g ≫ t ≫ X ⊴ᵣ k) (homNatIso_hom_app h X Y' f)).symm)

end General

section Dual

variable {B : Type u₁} [Category.{v} B] [MonoidalCategory B]

/-- Example. A monoidal category in which every object `X` has a dual `D X` acts on itself, and the
tensor products `D X ⊗ Y` are internal co-Homs. -/
def dualTensor (D : B → B) [∀ X, ExactPairing X (D X)] (X Y : B) : InternalCoHom B X Y :=
  ofAdjunction (L := tensorLeft (D X)) (tensorLeftAdjunction X (D X)) Y

/-- For these internal co-Homs the isomorphism is the bijection of the duality between the morphisms
`D X ⊗ Y ⟶ Z` and the morphisms `Y ⟶ X ⊗ Z`. -/
theorem homNatIso_dualTensor (D : B → B) [∀ X, ExactPairing X (D X)] (X Y : B) {Z : B}
    (f : D X ⊗ Y ⟶ Z) :
    (homNatIso (dualTensor D) Y Z).hom.app X f = tensorLeftHomEquiv Y X (D X) Z f :=
  congrArg (fun e : (D X ⊗ Y ⟶ Z) ≃ (Y ⟶ X ⊗ Z) => e f)
    (congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) Y) Z)

end Dual

end Published2.InternalCoHomNatIsoSanity
