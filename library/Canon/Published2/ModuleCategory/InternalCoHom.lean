/-
Internal co-Homs in a category on which a monoidal category acts from the right.
-/
import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-!
# Internal co-Homs

Let a monoidal category `B` act from the right on a category `M` (Mathlib's
`MonoidalRightAction B M`, with the module product `X ⊙ᵣ Z`). For two objects `X`, `Y` of `M` the
morphisms `Y ⟶ X ⊙ᵣ Z` form a covariant functor of `Z`; an object of `B` that corepresents it is an
internal co-Hom `⟨X, Y⟩`. This is the notion dual to the internal Hom of a module category.

* `Published2.InternalCoHom B X Y`: a corepresenting object with its natural bijections.

The coevaluation and the functoriality are in
`Canon.Published2.ModuleCategory.InternalCoHom.Functor`.
-/

namespace Published2

open CategoryTheory MonoidalCategory MonoidalRightAction

universe v₁ u₁ v₂ u₂

variable (B : Type u₁) [Category.{v₁} B] [MonoidalCategory B] {M : Type u₂} [Category.{v₂} M]
  [MonoidalRightAction B M]

/-- An internal co-Hom `⟨X, Y⟩` of two objects `X`, `Y` of a category `M` on which the monoidal
category `B` acts from the right: an object `obj` of `B` that corepresents the functor sending an
object `Z` of `B` to the set of morphisms `Y ⟶ X ⊙ᵣ Z` of `M`. It is given with the corepresenting
bijections `homEquiv Z` between the morphisms `obj ⟶ Z` of `B` and the morphisms `Y ⟶ X ⊙ᵣ Z` of
`M`, which are natural in `Z`.

See more: standard notion (the dual of the internal Hom of a module category: Etingof, Gelaki, Nikshych and Ostrik, Tensor Categories, Definition 7.9.2)
Convention: the arguments stand in the order of an internal Hom from X to Y, so ⟨X, Y⟩ is contravariant in X and covariant in Y. A term is one corepresentation; that it exists is not asserted. -/
structure InternalCoHom (X Y : M) where
  /-- The corepresenting object `⟨X, Y⟩`. -/
  obj : B
  /-- The corepresenting bijections. -/
  homEquiv (Z : B) : (obj ⟶ Z) ≃ (Y ⟶ X ⊙ᵣ Z)
  homEquiv_naturality : ∀ {Z Z' : B} (f : obj ⟶ Z) (g : Z ⟶ Z'),
    homEquiv Z' (f ≫ g) = homEquiv Z f ≫ X ⊴ᵣ g

end Published2
