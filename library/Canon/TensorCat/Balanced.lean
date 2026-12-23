/-
Balanced functors out of a product of a right module category and a left module category,
and the transformations between them.
-/
import Canon.TensorCat.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-!
# Balanced functors

Let a monoidal category `C` act on `M` from the right and on `N` from the left (Mathlib's
`MonoidalRightAction C M` and `MonoidalLeftAction C N`), all three categories and a target
`L` being `k`-linear. A functor of two variables `M × N → L` is `C`-balanced when it comes
with isomorphisms `F (m ⊙ᵣ c, n) ≅ F (m, c ⊙ₗ n)` that move the acting object from one
variable to the other, coherently with the associators and the unitors of the two actions.

* `TensorCat.BalancedFunctor k C M N L`: balanced functors, right exact and linear in each
  variable.
* `TensorCat.BalancedFunctor.Hom`: balanced transformations.

Balanced transformations are the morphisms of a category of balanced functors, defined in
`Canon.TensorCat.BalancedCategory`, together with the action of `C` on a module category as
a balanced functor on the product with `C`; composition of a balanced functor with a right
exact linear functor is in `Canon.TensorCat.RelativeDeligne`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

/-- A `C`-balanced functor from `M × N` to `L`, where the monoidal category `C` acts on `M`
from the right and on `N` from the left: a functor of two variables that is right exact and
`k`-linear in each variable, with a balancing isomorphism
`F (m ⊙ᵣ c, n) ≅ F (m, c ⊙ₗ n)` natural in `m`, `c` and `n`, such that
* (pentagon) the two ways from `F (m ⊙ᵣ (c ⊗ c'), n)` to `F (m, c ⊙ₗ (c' ⊙ₗ n))` agree:
  balancing `c ⊗ c'` at once and then applying the associator of the left action, or
  applying the associator of the right action and then balancing `c'` and `c` in turn;
* (triangle) balancing the unit object and then removing it with the unitor of the left
  action is removing it with the unitor of the right action.

The definition is given for any monoidal category `C` and any preadditive `k`-linear
categories `M`, `N`, `L`. The case of the source is that of a `k`-linear monoidal category
`C` and of abelian categories.

Convention: the functor of two variables is given in curried form `M ⥤ N ⥤ L`.

See more: dsps-dualizable-tensor-categories p.41 -/
structure BalancedFunctor (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] (M : Type u) [Category.{v} M] [Preadditive M] [Linear k M]
    [MonoidalRightAction C M] (N : Type u) [Category.{v} N] [Preadditive N] [Linear k N]
    [MonoidalLeftAction C N] (L : Type u) [Category.{v} L] [Preadditive L] [Linear k L] where
  /-- The underlying functor of two variables, `m ↦ n ↦ F (m, n)`. -/
  functor : M ⥤ N ⥤ L
  /-- The functor is right exact and `k`-linear in each variable. -/
  isRightExactBilinear : IsRightExactBilinear k functor
  /-- The balancing isomorphism `F (m ⊙ᵣ c, n) ≅ F (m, c ⊙ₗ n)`. -/
  balancing (m : M) (c : C) (n : N) :
    (functor.obj (m ⊙ᵣ c)).obj n ≅ (functor.obj m).obj (c ⊙ₗ n)
  /-- The balancing is natural in the three variables. -/
  balancing_naturality {m m' : M} {c c' : C} {n n' : N} (f : m ⟶ m') (g : c ⟶ c')
      (h : n ⟶ n') :
    (functor.map (f ⊙ᵣₘ g)).app n ≫ (functor.obj (m' ⊙ᵣ c')).map h ≫
        (balancing m' c' n').hom =
      (balancing m c n).hom ≫ (functor.map f).app (c ⊙ₗ n) ≫
        (functor.obj m').map (g ⊙ₗₘ h)
  /-- The pentagon: compatibility of the balancing with the associators of the actions. -/
  pentagon (m : M) (c c' : C) (n : N) :
    (functor.map (αᵣ m c c').hom).app n ≫ (balancing (m ⊙ᵣ c) c' n).hom ≫
        (balancing m c (c' ⊙ₗ n)).hom =
      (balancing m (c ⊗ c') n).hom ≫ (functor.obj m).map (αₗ c c' n).hom
  /-- The triangle: compatibility of the balancing with the unitors of the actions. -/
  triangle (m : M) (n : N) :
    (balancing m (𝟙_ C) n).hom ≫ (functor.obj m).map (λₗ n).hom =
      (functor.map (ρᵣ m).hom).app n

/-- A `C`-balanced transformation between two `C`-balanced functors `F` and `G`: a natural
transformation of the underlying functors of two variables that commutes with the two
balancing isomorphisms, `β_F ≫ η (m, c ⊙ₗ n) = η (m ⊙ᵣ c, n) ≫ β_G`.

See more: dsps-dualizable-tensor-categories p.41 -/
@[ext]
structure BalancedFunctor.Hom {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
    [MonoidalRightAction C M] {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
    [MonoidalLeftAction C N] {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]
    (F G : BalancedFunctor k C M N L) where
  /-- The underlying natural transformation. -/
  natTrans : F.functor ⟶ G.functor
  /-- The transformation commutes with the balancing isomorphisms. -/
  comm (m : M) (c : C) (n : N) :
    (F.balancing m c n).hom ≫ (natTrans.app m).app (c ⊙ₗ n) =
      (natTrans.app (m ⊙ᵣ c)).app n ≫ (G.balancing m c n).hom

end TensorCat
