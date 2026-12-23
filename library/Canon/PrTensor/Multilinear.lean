/-
Functors of several variables between linear categories that are cocontinuous and linear in
each variable.
-/
import Mathlib.Algebra.Ring.Defs
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Functors of several variables, cocontinuous and linear in each

The multimorphisms of the 2-category `Pr` of locally presentable `k`-linear categories are the
functors of several variables that preserve small colimits and are `k`-linear in each variable
separately.  A functor of the variables `x i`, `i : I`, with values in `D` is given here as a
functor out of the product category `∀ i, C i`.

## Main definitions

* `PrTensor.single x i`: the functor `C i ⥤ ∀ j, C j` that lets the `i`-th coordinate vary and
  keeps the other coordinates at those of `x`.
* `PrTensor.IsCocontinuousMultilinear k F`: the functor `F` of several variables is additive,
  `k`-linear and cocontinuous in each variable.
-/

namespace PrTensor

open CategoryTheory CategoryTheory.Limits

universe w v u

variable {I : Type} [DecidableEq I] {C : I → Type u} [∀ i, Category.{v} (C i)]

/-- The `j`-th coordinate of the functor that lets the `i`-th coordinate vary: the identity
functor of `C i` when `j` is `i`, and the constant functor at `x j` otherwise. -/
def singleComponent (x : ∀ j, C j) (i j : I) : C i ⥤ C j :=
  if h : i = j then h ▸ 𝟭 (C i) else (Functor.const (C i)).obj (x j)

/-- The functor from the `i`-th category of a family to the product of the family that sends
an object `y` to the family with `y` in the `i`-th coordinate and `x j` in every other
coordinate `j`, and a morphism to the family with this morphism in the `i`-th coordinate and
identities elsewhere.  Composing a functor of several variables with it gives the functor of
the `i`-th variable alone, the other variables being fixed at the coordinates of `x`. -/
def single (x : ∀ j, C j) (i : I) : C i ⥤ ∀ j, C j :=
  Functor.pi' (singleComponent x i)

/-- A functor `F` of several variables, from the product of the `k`-linear categories `C i` to
the `k`-linear category `D`, is *cocontinuous and linear in each variable* when, for every
index `i` and every choice `x` of objects for the other variables, the functor
`y ↦ F (x with y at i)` from `C i` to `D` is additive, is `k`-linear on morphisms and
preserves all small colimits.  For one variable this is a cocontinuous linear functor, for two
a cocontinuous bilinear functor, and for no variable every functor qualifies: it is an object
of `D`.

See more: bzbj-integrating-quantum-groups p.22
See more: brochier-jordan-snyder-dualizability p.22
Convention: a functor of the variables indexed by `I` is a functor out of the product category; the condition is on each variable separately, the others being fixed, as for the bilinear functors of the Deligne–Kelly product; small colimits are indexed by categories of the universe of the morphisms. -/
def IsCocontinuousMultilinear {I : Type} [DecidableEq I] {C : I → Type u}
    [∀ i, Category.{v} (C i)] (k : Type w) [Semiring k] [∀ i, Preadditive (C i)]
    [∀ i, Linear k (C i)] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
    (F : (∀ i, C i) ⥤ D) : Prop :=
  ∀ (i : I) (x : ∀ j, C j), (single x i ⋙ F).Additive ∧ (single x i ⋙ F).Linear k ∧
    PreservesColimitsOfSize.{v, v} (single x i ⋙ F)

end PrTensor
