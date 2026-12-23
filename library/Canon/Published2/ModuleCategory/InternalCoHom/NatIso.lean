/-
The corepresenting bijections of internal co-Homs are natural in the first object.
-/
import Canon.Published2.ModuleCategory.InternalCoHom.Functor
import Mathlib.CategoryTheory.Yoneda

/-!
# Naturality of internal co-Homs in the first object

* `Published2.InternalCoHom.homNatIso`: the bijections between the morphisms `⟨X, Y⟩ ⟶ Z` and the
  morphisms `Y ⟶ X ⊙ᵣ Z`, as an isomorphism of functors of `X`.
-/

namespace Published2.InternalCoHom

open CategoryTheory MonoidalCategory MonoidalRightAction Opposite

universe v u₁ u₂

variable {B : Type u₁} [Category.{v} B] [MonoidalCategory B] {M : Type u₂} [Category.{v} M]
  [MonoidalRightAction B M]

/-- The corepresenting bijections respect the morphisms induced by morphisms of the first object. -/
theorem homEquiv_map_comp {X X' Y : M} (h' : InternalCoHom B X' Y) (h : InternalCoHom B X Y)
    (g : X ⟶ X') {Z : B} (f : h.obj ⟶ Z) :
    h'.homEquiv Z (map h' h g (𝟙 Y) ≫ f) = h.homEquiv Z f ≫ g ⊵ᵣ Z := by
  simp [homEquiv_eq, ← action_exchange]

/-- The corepresenting bijections of the internal co-Homs `⟨X, Y⟩` are natural in `X`: for a choice
of internal co-Homs they are an isomorphism from the functor `X ↦ Hom(⟨X, Y⟩, Z)` to the functor
`X ↦ Hom(Y, X ⊙ᵣ Z)` on `M`.

See more: standard notion (the dual of the naturality of an internal Hom in its first object: Etingof, Gelaki, Nikshych and Ostrik, Tensor Categories, (7.21))
Convention: the morphisms of both categories lie in one universe. -/
def homNatIso (h : ∀ X Y : M, InternalCoHom B X Y) (Y : M) (Z : B) :
    ((bifunctor h).flip.obj Y).rightOp ⋙ yoneda.obj Z ≅ actionRight M Z ⋙ coyoneda.obj (op Y) :=
  NatIso.ofComponents (fun X => ((h X Y).homEquiv Z).toIso) fun {X X'} g => by
    ext f
    exact homEquiv_map_comp (h X' Y) (h X Y) g f

end Published2.InternalCoHom
