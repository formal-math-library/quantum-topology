/-
The action functors of module categories as balanced functors.
-/
import Canon.Published3.TensorCat.BimoduleBalancedFunctor
import Canon.TensorCat.BimoduleBalancedAction

/-!
# Action functors as balanced functors

A monoidal category `C` acts on itself from both sides by the tensor product.  The action functor
`C × N → N` of a left `C`-module category is then `C`-balanced, and so is the action functor
`M × C → M` of a right one.  These balanced functors are universal: they exhibit `N` as the relative
Deligne tensor product of `C` and `N`, and `M` as that of `M` and `C`.

## Main definitions

* `Published3.balancedLeftAction k C N h`: the action functor of a left `C`-module category `N`.
* `Published3.balancedRightAction k C M h`: the action functor of a right `C`-module category `M`.
* `Published3.bimoduleBalancedRightAction k A B M h`: the right action functor of a bimodule
  category, as a balanced functor of bimodule categories.
-/

namespace Published3

open CategoryTheory MonoidalCategory TensorCat

universe w v u

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [Linear k C]

/-- The **action functor** `C × N → N`, `(c, n) ↦ c ⊙ₗ n`, of a left `C`-module category `N` as a
`C`-balanced functor.  Its balancing `(c ⊗ x) ⊙ₗ n ≅ c ⊙ₗ (x ⊙ₗ n)` is the associator of the action.
The action has to be right exact and `k`-linear in each variable.

See more: standard notion (C. Douglas, C. Schommer-Pries, N. Snyder, The balanced tensor product of module
categories) -/
def balancedLeftAction (N : Type u) [Category.{v} N] [Preadditive N] [Linear k N]
    [MonoidalLeftAction C N]
    (h : IsRightExactBilinear k (MonoidalLeftAction.curriedAction C N)) :
    BalancedFunctor k C C N N :=
  BalancedFunctor.ofLeftAction k C N h

/-- The **action functor** `M × C → M`, `(m, c) ↦ m ⊙ᵣ c`, of a right `C`-module category `M` as a
`C`-balanced functor.  Its balancing `(m ⊙ᵣ x) ⊙ᵣ c ≅ m ⊙ᵣ (x ⊗ c)` is the associator of the action.
The action has to be right exact and `k`-linear in each variable.

See more: standard notion (C. Douglas, C. Schommer-Pries, N. Snyder, The balanced tensor product of module
categories) -/
def balancedRightAction (M : Type u) [Category.{v} M] [Preadditive M] [Linear k M]
    [MonoidalRightAction C M]
    (h : IsRightExactBilinear k (MonoidalRightAction.curriedAction C M)) :
    BalancedFunctor k C M C M :=
  BalancedFunctor.ofRightAction k C M h

/-- The **right action functor** `M × C → M`, `(m, c) ↦ m ⊙ᵣ c`, of an `A`–`C`-bimodule category `M`
as a balanced functor of bimodule categories.  It commutes with the left actions of `A` by the
middle associator `(a ⊙ₗ m) ⊙ᵣ c ≅ a ⊙ₗ (m ⊙ᵣ c)`, and with the right actions of `C` by the
associator `m ⊙ᵣ (c ⊗ x) ≅ (m ⊙ᵣ c) ⊙ᵣ x`.

See more: standard notion (C. Douglas, C. Schommer-Pries, N. Snyder, The balanced tensor product of module
categories) -/
def bimoduleBalancedRightAction (A : Type u) [Category.{v} A] [MonoidalCategory A] (M : Type u)
    [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction A M]
    [MonoidalRightAction C M] [BimoduleCategory A C M]
    (h : IsRightExactBilinear k (MonoidalRightAction.curriedAction C M)) :
    BimoduleBalancedFunctor k A C C M C M where
  toBalancedFunctor := BalancedFunctor.ofRightAction k C M h
  leftLinear := BalancedFunctor.ofRightAction.leftLinear k A C M h
  rightLinear := BalancedFunctor.ofRightAction.rightLinear k C M h
  isBimoduleBalanced := BalancedFunctor.isBimoduleBalanced_ofRightAction k A C M h

end Published3
