import Canon.Lemmas.Links2.InternalCoHom.Unique
import Canon.Lemmas.PrTensor.InternalHomAction
import Canon.TensorCat.Bimodule

/-!
# Internal co-Homs and duals

Let a monoidal category `B` act on `M` from the right, and let `⟨X, Y⟩` be internal co-Homs. An
object that acts on one of the two variables can be moved out of the co-Hom, or to the other
variable, where its dual acts.

* `Published2.InternalCoHom.tensorLeft`, `Published2.InternalCoHom.tensorLeftIso`: the isomorphism
  `⟨X ⊙ᵣ b', Y⟩ ≅ b ⊗ ⟨X, Y⟩` for a left dual `b'` of an object `b` of `B`.
* `Published2.InternalCoHom.actLeft`, `Published2.InternalCoHom.actLeftIso`: the isomorphism
  `⟨a' ⊙ₗ X, Y⟩ ≅ ⟨X, a ⊙ₗ Y⟩` for a left dual `a'` of an object `a` of a monoidal category `A` that
  acts on `M` from the left, when `M` is an `A`-`B`-bimodule category.
-/

namespace Published2.InternalCoHom

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction
open TensorCat.BimoduleCategory

section Right

universe v₁ u₁ v₂ u₂

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] {M : Type u₂} [Category.{v₂} M]
  [MonoidalRightAction B M]

/-- If `b'` is a left dual of the object `b` of `B`, and `⟨X, Y⟩` is an internal co-Hom, then
`b ⊗ ⟨X, Y⟩` is an internal co-Hom `⟨X ⊙ᵣ b', Y⟩`, by the bijections
`Hom(b ⊗ ⟨X, Y⟩, Z) ≅ Hom(⟨X, Y⟩, b' ⊗ Z) ≅ Hom(Y, X ⊙ᵣ (b' ⊗ Z)) ≅ Hom(Y, (X ⊙ᵣ b') ⊙ᵣ Z)`.

See more: standard notion (the dual of the canonical isomorphisms of internal Homs: Etingof, Gelaki, Nikshych and Ostrik, Tensor Categories, (7.26))
Convention: the left dual `b'` of `b` has the evaluation `b ⊗ b' ⟶ 𝟙_ B`. -/
def tensorLeft {X Y : M} (h : InternalCoHom B X Y) (b b' : B) [ExactPairing b' b] :
    InternalCoHom B (X ⊙ᵣ b') Y where
  obj := b ⊗ h.obj
  homEquiv Z := (tensorLeftHomEquiv h.obj b' b Z).trans
    ((h.homEquiv (b' ⊗ Z)).trans (αᵣ X b' Z).homToEquiv)
  homEquiv_naturality f g := by
    simp [tensorLeftHomEquiv_naturality, h.homEquiv_naturality]

/-- The canonical isomorphism `⟨X ⊙ᵣ b', Y⟩ ≅ b ⊗ ⟨X, Y⟩` of internal co-Homs, for a left dual `b'`
of the object `b` of `B`: it is matched with the identities of `X ⊙ᵣ b'` and `Y`.

See more: standard notion (the dual of the canonical isomorphisms of internal Homs: Etingof, Gelaki, Nikshych and Ostrik, Tensor Categories, (7.26))
Convention: the left dual `b'` of `b` has the evaluation `b ⊗ b' ⟶ 𝟙_ B`. -/
def tensorLeftIso {X Y : M} (h : InternalCoHom B X Y) (b : B) {b' : B} [ExactPairing b' b]
    (h' : InternalCoHom B (X ⊙ᵣ b') Y) : h'.obj ≅ b ⊗ h.obj :=
  h'.uniqueIso (h.tensorLeft b b')

end Right

section Bimodule

universe v u

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {B : Type u} [Category.{v} B]
  [MonoidalCategory B] {M : Type u} [Category.{v} M] [MonoidalLeftAction A M]
  [MonoidalRightAction B M] [TensorCat.BimoduleCategory A B M]

/-- If `a'` is a left dual of the object `a` of `A`, then an internal co-Hom `⟨X, a ⊙ₗ Y⟩` is also
an internal co-Hom `⟨a' ⊙ₗ X, Y⟩`, by the bijections
`Hom(a ⊙ₗ Y, X ⊙ᵣ Z) ≅ Hom(Y, a' ⊙ₗ (X ⊙ᵣ Z)) ≅ Hom(Y, (a' ⊙ₗ X) ⊙ᵣ Z)`.

See more: standard textbooks
Convention: the left dual `a'` of `a` has the evaluation `a ⊗ a' ⟶ 𝟙_ A`. -/
def actLeft {X Y : M} {a : A} (h : InternalCoHom B X (a ⊙ₗ Y)) (a' : A) [ExactPairing a' a] :
    InternalCoHom B (a' ⊙ₗ X) Y where
  obj := h.obj
  homEquiv Z := (h.homEquiv Z).trans
    (((PrTensorLemmas.actionLeftAdjunction a' a).homEquiv Y (X ⊙ᵣ Z)).trans
      (middleAssocIso a' X Z).symm.homToEquiv)
  homEquiv_naturality {Z Z'} f g := by
    have h₁ : a' ⊴ₗ X ⊴ᵣ g ≫ (middleAssocIso a' X Z').inv =
        (middleAssocIso a' X Z).inv ≫ (a' ⊙ₗ X) ⊴ᵣ g := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      simpa using (middleAssocIso_hom_naturality (𝟙 a') (𝟙 X) g).symm
    have h₂ := (congrArg (_) (h.homEquiv_naturality f g)).trans
      ((PrTensorLemmas.actionLeftAdjunction a' a).homEquiv_naturality_right (h.homEquiv Z f)
        (X ⊴ᵣ g))
    exact (congrArg (· ≫ (middleAssocIso a' X Z').inv) h₂).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans (Category.assoc _ _ _).symm))

/-- The canonical isomorphism `⟨a' ⊙ₗ X, Y⟩ ≅ ⟨X, a ⊙ₗ Y⟩` of internal co-Homs, for a left dual `a'`
of the object `a` of `A`: it is matched with the identities of `a' ⊙ₗ X` and `Y`.

See more: standard textbooks
Convention: the left dual `a'` of `a` has the evaluation `a ⊗ a' ⟶ 𝟙_ A`. -/
def actLeftIso {X Y : M} {a a' : A} [ExactPairing a' a] (h : InternalCoHom B (a' ⊙ₗ X) Y)
    (h' : InternalCoHom B X (a ⊙ₗ Y)) : h.obj ≅ h'.obj :=
  h.uniqueIso (h'.actLeft a')

end Bimodule

end Published2.InternalCoHom
