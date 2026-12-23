/-
Balanced functors on a product of module categories, in the form of Douglas, Schommer-Pries and
Snyder: a functor on the product category with one natural isomorphism as balancing.
-/
import Canon.TensorCat.LinearFunctor
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-!
# `C`-balanced functors

A monoidal category `C` acts on a category `M` from the right and on a category `N` from the
left. A functor `F : M × N ⥤ L` is `C`-balanced when it carries a natural isomorphism between
the two functors `M × C × N ⥤ L` that let `C` act on the first or on the second variable before
`F` is applied, coherent with the associativity and unit constraints of the two actions.

## Main definition

* `TensorCat.CBalancedFunctor k C M N L`: the `C`-balanced functors from `M × N` to `L` that
  are right exact and `k`-linear in each variable.

The two functors on `M × C × N` are `TensorCat.CBalancedFunctor.actFirst` and
`TensorCat.CBalancedFunctor.actSecond`. The same notion with the functor of two variables in
curried form and the balancing given componentwise is `TensorCat.BalancedFunctor`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction Prod

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {M : Type u} [Category.{v} M] {N : Type u} [Category.{v} N]
variable {L : Type u} [Category.{v} L]

/-- The functor `F ∘ (⊗_M × id_N) : M × C × N ⥤ L`, for a functor `F : M × N ⥤ L` and a right
action of `C` on `M`: it sends `(m, c, n)` to `F (m ⊙ᵣ c, n)` and a triple of morphisms
`(f, g, h)` to `F (f ⊙ᵣ g, h)`. -/
abbrev CBalancedFunctor.actFirst (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [MonoidalRightAction C M] (F : M × N ⥤ L) : (M × C) × N ⥤ L where
  obj x := F.obj (x.1.1 ⊙ᵣ x.1.2, x.2)
  map f := F.map ((f.1.1 ⊙ᵣₘ f.1.2) ×ₘ f.2)
  map_id x := by
    rw [← F.map_id]
    congr 1
    simp
  map_comp f g := by
    rw [← F.map_comp]
    congr 1
    simp

/-- The functor `F ∘ (id_M × ⊗_N) : M × C × N ⥤ L`, for a functor `F : M × N ⥤ L` and a left
action of `C` on `N`: it sends `(m, c, n)` to `F (m, c ⊙ₗ n)` and a triple of morphisms
`(f, g, h)` to `F (f, g ⊙ₗ h)`. -/
abbrev CBalancedFunctor.actSecond (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [MonoidalLeftAction C N] (F : M × N ⥤ L) : (M × C) × N ⥤ L where
  obj x := F.obj (x.1.1, x.1.2 ⊙ₗ x.2)
  map f := F.map (f.1.1 ×ₘ (f.1.2 ⊙ₗₘ f.2))
  map_id x := by
    rw [← F.map_id]
    congr 1
    simp
  map_comp f g := by
    rw [← F.map_comp]
    congr 1
    simp

/-- A `C`-balanced functor from `M × N` to `L`, for a monoidal category `C` that acts on `M`
from the right and on `N` from the left, the categories `M`, `N` and `L` being `k`-linear: a
functor `F : M × N ⥤ L` that is `k`-linear and right exact in each variable separately, with a
natural isomorphism `α` from `F ∘ (⊗_M × id_N)` to `F ∘ (id_M × ⊗_N)`, of components
`α_{m,c,n} : F (m ⊙ᵣ c, n) ≅ F (m, c ⊙ₗ n)`, such that
* (pentagon) the two ways from `F (m ⊙ᵣ (c ⊗ c'), n)` to `F (m, c ⊙ₗ (c' ⊙ₗ n))` agree: the
  associator of the right action followed by `α` at `c'` and then `α` at `c`, or `α` at
  `c ⊗ c'` followed by the associator of the left action;
* (triangle) `α` at the unit object followed by the unitor of the left action is the unitor of
  the right action.

The definition is given for any monoidal category `C` and any preadditive `k`-linear categories
`M`, `N`, `L`; the source has a `k`-linear monoidal category `C`.

Convention: a right or left module category structure is Mathlib's `MonoidalRightAction` or `MonoidalLeftAction`, and the product `M × C × N` is bracketed as `(M × C) × N`.

See more: dsps-dualizable-tensor-categories p.41
See more: dsps-dualizable-tensor-categories p.41 -/
structure CBalancedFunctor (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] (M : Type u) [Category.{v} M] [Preadditive M] [Linear k M]
    [MonoidalRightAction C M] (N : Type u) [Category.{v} N] [Preadditive N] [Linear k N]
    [MonoidalLeftAction C N] (L : Type u) [Category.{v} L] [Preadditive L] [Linear k L] where
  /-- The underlying functor `F : M × N ⥤ L`. -/
  functor : M × N ⥤ L
  /-- The functor is right exact and `k`-linear in each variable. -/
  isRightExactBilinear : IsRightExactBilinear k (Functor.curry.obj functor)
  /-- The balancing `α`, a natural isomorphism of functors on `M × C × N`. -/
  balancing : CBalancedFunctor.actFirst C functor ≅ CBalancedFunctor.actSecond C functor
  /-- The pentagon: compatibility of the balancing with the associators of the actions. -/
  pentagon (m : M) (c c' : C) (n : N) :
    functor.map ((αᵣ m c c').hom ×ₘ 𝟙 n) ≫ balancing.hom.app ((m ⊙ᵣ c, c'), n) ≫
        balancing.hom.app ((m, c), c' ⊙ₗ n) =
      balancing.hom.app ((m, c ⊗ c'), n) ≫ functor.map (𝟙 m ×ₘ (αₗ c c' n).hom)
  /-- The triangle: compatibility of the balancing with the unitors of the actions. -/
  triangle (m : M) (n : N) :
    balancing.hom.app ((m, 𝟙_ C), n) ≫ functor.map (𝟙 m ×ₘ (λₗ n).hom) =
      functor.map ((ρᵣ m).hom ×ₘ 𝟙 n)

end TensorCat
