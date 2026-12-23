/-
Compact projective objects of a linear category and categories with enough compact
projectives.
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.ObjectProperty.ColimitsClosure

/-!
# Compact projective objects

Brochier, Jordan and Snyder work with `k`-linear categories that are locally presentable,
with cocontinuous `k`-linear functors between them. In the files of this folder such a
category is a type `C : Type (u + 1)` with `Category.{u} C`, `Preadditive C`, `Linear k C`
for `k : Type u`, and Mathlib's `IsLocallyPresentable.{u} C`; a cocontinuous linear functor
is a functor `F` with `F.Linear k` and `PreservesColimitsOfSize.{u, u} F`; a compact object
is a finitely presentable object, Mathlib's `IsFinitelyPresentable.{u}`.

* `PrTensor.IsCompactProjective k c`: the linear functor `Hom(c, -)` preserves small colimits.
* `PrTensor.HasEnoughCompactProjectives k C`: small colimits exist and a small family of
  compact projective objects generates `C` under them.
-/

namespace PrTensor

open CategoryTheory CategoryTheory.Limits Opposite

universe u

variable (k : Type u) [Field k] {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C]

/-- An object `c` of a `k`-linear category is compact projective when the functor
`Hom(c, -)`, taken with values in `k`-vector spaces, preserves all small colimits.

See more: brochier-jordan-snyder-dualizability p.20 -/
def IsCompactProjective (c : C) : Prop :=
  PreservesColimitsOfSize.{u, u} ((linearCoyoneda k C).obj (op c))

variable (C) in
/-- A `k`-linear category has enough compact projectives when it has all small colimits and
some small family of compact projective objects generates it under small colimits: the
smallest class of objects that contains the family and is closed under isomorphisms and
under colimits of every small shape is the class of all objects.

See more: brochier-jordan-snyder-dualizability p.20 -/
def HasEnoughCompactProjectives : Prop :=
  HasColimitsOfSize.{u, u} C ∧
    ∃ (ι : Type u) (G : ι → C), (∀ i, IsCompactProjective k (G i)) ∧
      (ObjectProperty.ofObj G).colimitsClosure (fun J : Cat.{u, u} => (J : Type u)) = ⊤

end PrTensor
