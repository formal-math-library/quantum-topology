/-
Internal co-Homs as functors of module categories.
-/
import Canon.Lemmas.Links2.RightAction.Linear
import Canon.Published2.ModuleCategory.InternalCoHom.Comparison

/-!
# Internal co-Homs as module functors

Let a monoidal category `B` act from the right on a category `M`, and let every object of `B` have
a right dual. The canonical isomorphisms `⟨X, Y ⊙ᵣ b⟩ ≅ ⟨X, Y⟩ ⊗ b` make `Y ↦ ⟨X, Y⟩` a functor of
right `B`-module categories from `M` to `B`.

* `Published2.InternalCoHom.rightLinear`: the structure of a right module functor on
  `Y ↦ ⟨X, Y⟩`.
-/

namespace Published2.InternalCoHom

open CategoryTheory MonoidalCategory MonoidalRightAction Opposite

universe v₁ u₁ v₂ u₂

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] {M : Type u₂} [Category.{v₂} M]
  [MonoidalRightAction B M]

/-- The structure of an oplax functor of right `B`-module categories on `Y ↦ ⟨X, Y⟩`, given by the
canonical morphisms `⟨X, Y ⊙ᵣ b⟩ ⟶ ⟨X, Y⟩ ⊗ b`. -/
@[instance_reducible]
def oplaxRightLinear (h : ∀ X Y : M, InternalCoHom B X Y) (X : M) :
    ((bifunctor h).obj (op X)).OplaxRightLinear B where
  δᵣ Y b := actComparison (h X Y) (h X (Y ⊙ᵣ b))
  δᵣ_naturality_right Y _ _ f := map_comp_actComparison_right (h X Y) _ _ f
  δᵣ_naturality_left f _ := map_comp_actComparison_left _ _ _ _ f
  δᵣ_associativity _ _ _ := actComparison_tensor _ _ _ _
  δᵣ_unitality_inv _ := (map_comp_actComparison_unit _ _).symm

/-- The structure of a functor of right `B`-module categories on the functor `Y ↦ ⟨X, Y⟩` from `M`
to `B`, for a choice of internal co-Homs and when every object of `B` has a right dual: the
canonical isomorphisms `⟨X, Y ⊙ᵣ b⟩ ≅ ⟨X, Y⟩ ⊗ b`. The category `B` acts on itself by its tensor
product.

See more: standard notion (the dual of the module functor N ↦ Hom(M, N) of internal Homs: Etingof, Gelaki, Nikshych and Ostrik, Tensor Categories, Corollary 7.9.5) -/
@[instance_reducible]
noncomputable def rightLinear [RightRigidCategory B] (h : ∀ X Y : M, InternalCoHom B X Y) (X : M) :
    ((bifunctor h).obj (op X)).RightLinear B :=
  letI := oplaxRightLinear h X
  letI : ∀ (Y : M) (b : B), IsIso (Functor.OplaxRightLinear.δᵣ ((bifunctor h).obj (op X)) Y b) :=
    fun Y b => isIso_actComparison (h X Y) (h X (Y ⊙ᵣ b))
  .ofIsIso _

end Published2.InternalCoHom
