/-
Balanced functors out of a product of two bimodule categories that commute with the outer actions.
-/
import Canon.TensorCat.BimoduleBalanced

/-!
# Balanced functors of bimodule categories

Let `M` be an `A`–`B`-bimodule category, `N` a `B`–`C`-bimodule category and `P` an
`A`–`C`-bimodule category.  A `B`-balanced functor `M × N → P` sees only the two actions of `B`.  It
is a balanced functor of bimodule categories when it also commutes with the outer actions, that of
`A` on `M` and that of `C` on `N`.  The universal one makes the relative Deligne tensor product of
`M` and `N` an `A`–`C`-bimodule category.

## Main definition

* `Published3.BimoduleBalancedFunctor k A B C M N P`: these functors, with the isomorphisms by which
  they commute with the actions.
-/

namespace Published3

open CategoryTheory MonoidalCategory TensorCat

universe w v u

/-- A **balanced functor of bimodule categories** from `M × N` to `P`, where `M` is an
`A`–`B`-bimodule category, `N` a `B`–`C`-bimodule category and `P` an `A`–`C`-bimodule category, all
`k`-linear: a `B`-balanced functor `F : M × N → P`, right exact and `k`-linear in each variable,
with isomorphisms
* `F (a ⊙ₗ m, n) ≅ a ⊙ₗ F (m, n)`, coherent for the left actions of `A`, and
* `F (m, n ⊙ᵣ c) ≅ F (m, n) ⊙ᵣ c`, coherent for the right actions of `C`,

natural in all variables, that commute with each other up to the middle associator of `P`, and with
the balancing `F (m ⊙ᵣ b, n) ≅ F (m, b ⊙ₗ n)` up to the middle associators of `M` and of `N`.

The isomorphisms are given as linear structures, in the sense of Mathlib, on the functors `F (-, n)`
and `F (m, -)`.

See more: standard notion (J. Greenough, Monoidal 2-structure of bimodule categories) -/
structure BimoduleBalancedFunctor (k : Type w) [Field k] (A B C : Type u) [Category.{v} A]
    [MonoidalCategory A] [Category.{v} B] [MonoidalCategory B] [Category.{v} C]
    [MonoidalCategory C] (M : Type u) [Category.{v} M] [Preadditive M] [Linear k M]
    [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M] (N : Type u)
    [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
    [MonoidalRightAction C N] [BimoduleCategory B C N] (P : Type u) [Category.{v} P]
    [Preadditive P] [Linear k P] [MonoidalLeftAction A P] [MonoidalRightAction C P]
    [BimoduleCategory A C P] extends BalancedFunctor k B M N P where
  /-- For every `n` the functor `F (-, n)` commutes with the left actions of `A`. -/
  leftLinear (n : N) : (functor.flip.obj n).LeftLinear A
  /-- For every `m` the functor `F (m, -)` commutes with the right actions of `C`. -/
  rightLinear (m : M) : (functor.obj m).RightLinear C
  /-- The isomorphisms for the outer actions are natural and fit together with each other and with
  the balancing. -/
  isBimoduleBalanced : toBalancedFunctor.IsBimoduleBalanced A C

namespace BimoduleBalancedFunctor

variable {k : Type w} [Field k] {A B C : Type u} [Category.{v} A] [MonoidalCategory A]
  [Category.{v} B] [MonoidalCategory B] [Category.{v} C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction A M]
  [MonoidalRightAction B M] [BimoduleCategory A B M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
  [MonoidalRightAction C N] [BimoduleCategory B C N]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalLeftAction A P]
  [MonoidalRightAction C P] [BimoduleCategory A C P]

instance instLeftLinear (F : BimoduleBalancedFunctor k A B C M N P) (n : N) :
    (F.functor.flip.obj n).LeftLinear A :=
  F.leftLinear n

instance instRightLinear (F : BimoduleBalancedFunctor k A B C M N P) (m : M) :
    (F.functor.obj m).RightLinear C :=
  F.rightLinear m

end BimoduleBalancedFunctor

end Published3
