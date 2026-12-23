/-
Linear functors between linear categories in the right exact sense, and functors of two
variables that are linear in each variable.
-/
import Mathlib.Algebra.Field.Defs
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-!
# Right exact linear functors

Douglas, Schommer-Pries and Snyder build right exactness into the word linear: for them a
linear functor between linear categories is a functor that is linear on morphism spaces and
right exact. This file records that convention for categories that carry Mathlib's
`Preadditive` and `Linear k` structures.

* `TensorCat.IsRightExactLinear k F`: the functor `F` is additive and `k`-linear on
  morphisms and preserves finite colimits.
* `TensorCat.IsRightExactBilinear k F`: the functor of two variables `F : A ⥤ B ⥤ E` is
  right exact linear in each variable when the other one is fixed.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe w v u

/-- A functor between `k`-linear categories is right exact linear when it is additive and
`k`-linear on morphisms (`F (f + g) = F f + F g` and `F (a • f) = a • F f`) and preserves
finite colimits. Between abelian categories these are the additive `k`-linear functors
that are right exact.

See more: dsps-dualizable-tensor-categories p.38 -/
def IsRightExactLinear (k : Type w) [Field k] {A : Type u} [Category.{v} A] [Preadditive A]
    [Linear k A] {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] (F : A ⥤ B) : Prop :=
  F.Additive ∧ F.Linear k ∧ PreservesFiniteColimits F

/-- A functor of two variables, given in curried form `A ⥤ B ⥤ E`, is right exact
bilinear when it is right exact linear in the second variable for each fixed object of
`A`, and in the first variable for each fixed object of `B`.

See more: dsps-dualizable-tensor-categories p.39 -/
def IsRightExactBilinear (k : Type w) [Field k] {A : Type u} [Category.{v} A] [Preadditive A]
    [Linear k A] {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] {E : Type u}
    [Category.{v} E] [Preadditive E] [Linear k E] (F : A ⥤ B ⥤ E) : Prop :=
  (∀ X : A, IsRightExactLinear k (F.obj X)) ∧ ∀ Y : B, IsRightExactLinear k (F.flip.obj Y)

end TensorCat
