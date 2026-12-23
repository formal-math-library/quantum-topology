/-
Right module structures on balanced functors.
-/
import Canon.TensorCat.Balanced
import Canon.TensorCat.Bimodule
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Right module structures on balanced functors

Let `F : M × N → P` be an `A`-balanced functor, where `N` is an `A`–`E`-bimodule category and `E`
also acts on `P` from the right.  The functor commutes with the outer action of `E` when it comes
with isomorphisms `F (m, n ⊙ᵣ e) ≅ F (m, n) ⊙ᵣ e` that are compatible with everything in sight.

* `Published3.BalancedFunctor.RightModuleStructure F E`: the type of such isomorphisms.
-/

namespace Published3.BalancedFunctor

open CategoryTheory MonoidalCategory TensorCat
open Functor.OplaxRightLinear
open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

/-- A right `E`-module structure on an `A`-balanced functor `F : M × N → P`, where `N` is an
`A`–`E`-bimodule category and `P` a right `E`-module category: each functor `F (m, -)` from `N`
to `P` is a right `E`-module functor, with isomorphisms `F (m, n ⊙ᵣ e) ≅ F (m, n) ⊙ᵣ e`, and these
isomorphisms are natural in `m` and commute with the balancing of `F`.

See more: standard notion (Etingof, Nikshych and Ostrik, Fusion categories and homotopy theory, Section 3) -/
structure RightModuleStructure {k : Type w} [Field k] {A : Type u} [Category.{v} A]
    [MonoidalCategory A] {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
    [MonoidalRightAction A M] {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
    [MonoidalLeftAction A N] {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
    (F : BalancedFunctor k A M N P) (E : Type u) [Category.{v} E] [MonoidalCategory E]
    [MonoidalRightAction E N] [BimoduleCategory A E N] [MonoidalRightAction E P] where
  /-- Each functor `F (m, -)` is a right `E`-module functor. -/
  [rightLinear : ∀ m : M, (F.functor.obj m).RightLinear E]
  /-- The isomorphisms `F (m, n ⊙ᵣ e) ≅ F (m, n) ⊙ᵣ e` are natural in `m`. -/
  naturality {m m' : M} (f : m ⟶ m') (n : N) (e : E) :
    (F.functor.map f).app (n ⊙ᵣ e) ≫ δᵣ (F.functor.obj m') n e =
      δᵣ (F.functor.obj m) n e ≫ (F.functor.map f).app n ⊵ᵣ e
  /-- The two ways from `F (m ⊙ᵣ a, n ⊙ᵣ e)` to `F (m, a ⊙ₗ n) ⊙ᵣ e` agree. -/
  balancing (m : M) (a : A) (n : N) (e : E) :
    (F.balancing m a (n ⊙ᵣ e)).hom ≫
        (F.functor.obj m).map (BimoduleCategory.middleAssocIso a n e).inv ≫
          δᵣ (F.functor.obj m) (a ⊙ₗ n) e =
      δᵣ (F.functor.obj (m ⊙ᵣ a)) n e ≫ (F.balancing m a n).hom ⊵ᵣ e

end Published3.BalancedFunctor
