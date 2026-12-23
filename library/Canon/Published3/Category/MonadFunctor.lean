/-
Functors on which a monad acts from the right.
-/
import Canon.CategoryTheory.Monad.Algebra
import Mathlib.CategoryTheory.Monad.Adjunction

/-!
# Functors with an action of a monad

A monad `T` on a category `C` can act from the left on an object of `C` and from the right on a
functor that starts at `C`.  The second kind of action is used in the two-sided bar construction.
An adjunction `L ⊣ R` gives the main examples: the monad `X ↦ R (L X)` acts on `L`, and on every
functor of the form `X ↦ G (L X)`.

## Main definitions

* `Published3.MonadFunctor T D`: the functors to `D` with an action of the monad `T`.
* `Published3.MonadFunctor.IsMorphism M N τ`: the natural transformation `τ` respects the actions.
* `Published3.MonadFunctor.ofAdjunction adj G`: the action of the monad of an adjunction.
-/

open CategoryTheory

namespace Published3

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {E : Type u₃}
  [Category.{v₃} E]

/-- A **functor with an action of the monad** `T` on the category `C`, with values in `D`: a functor
`F` from `C` to `D` with morphisms `F (T X) ⟶ F X`, natural in `X`, that are compatible with the
unit and the multiplication of `T`.

See more: may-geometry-iterated-loop-spaces p.49 -/
abbrev MonadFunctor (T : Monad C) (D : Type u₂) [Category.{v₂} D] : Type _ := T.RightModule D

namespace MonadFunctor

variable {T : Monad C}

/-- The natural transformation `τ` between the functors of `M` and `N`, on which the monad `T` acts,
is a **morphism** of functors with an action: applying `τ` after the action of `T` on the first
functor is the same as applying it before the action on the second.

See more: may-geometry-iterated-loop-spaces p.49 -/
def IsMorphism (M N : MonadFunctor T D) (τ : M.F ⟶ N.F) : Prop := ∃ f : M ⟶ N, f.τ = τ

/-- The **action of the monad of an adjunction** `L ⊣ R` on the functor `X ↦ G (L X)`, for a functor
`G` on the category where `L` takes its values: the morphism `G (L (R (L X))) ⟶ G (L X)` is `G` of
the counit at `L X`.

See more: may-geometry-iterated-loop-spaces p.49; may-geometry-iterated-loop-spaces p.50 -/
def ofAdjunction {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (G : D ⥤ E) :
    MonadFunctor adj.toMonad E where
  F := L ⋙ G
  act := Functor.whiskerRight (Functor.whiskerLeft L adj.counit) G
  unit X := (G.map_comp _ _).symm.trans
    ((congrArg G.map (adj.left_triangle_components X)).trans (G.map_id _))
  assoc X := (G.map_comp _ _).symm.trans
    ((congrArg G.map (adj.counit.naturality (adj.counit.app (L.obj X)))).trans (G.map_comp _ _))

end MonadFunctor

end Published3
