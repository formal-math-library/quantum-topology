/-
Tensor functors between linear monoidal categories, tensor equivalence and braided
tensor equivalence of categories.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-!
# Tensor functors and tensor equivalences

A functor between monoidal categories becomes monoidal through extra data, which Mathlib
records as an instance `F.Monoidal` (the isomorphisms `𝟙 ≅ F 𝟙` and `F X ⊗ F Y ≅ F (X ⊗ Y)`
with the associativity and unit laws), or `F.Braided` when it is moreover compatible with
braidings. This file adds the conditions that make such a functor a tensor functor over a
field `k`, and the resulting relations between categories.

* `TensorCat.IsTensorFunctor k F`: the monoidal functor `F` is `k`-linear, faithful and
  exact.
* `TensorCat.IsTensorEquivalent k C D`: some tensor functor `C ⥤ D` is an equivalence.
* `TensorCat.IsBraidedEquivalent k C D`: some braided tensor functor `C ⥤ D` is an
  equivalence.

The categories are `k`-linear monoidal categories; nothing else is needed to state the
definitions.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v₁ v₂ u₁ u₂

/-- A monoidal functor `F` between `k`-linear monoidal categories is a tensor functor when
it is `k`-linear (additive, and `F (a • f) = a • F f` for scalars `a`), faithful, and exact,
meaning that it preserves finite limits and finite colimits. The monoidal structure of `F`
is the instance argument.

See more: egno-tensor-categories p.83 -/
def IsTensorFunctor (k : Type w) [Field k]
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] : Prop :=
  F.Additive ∧ F.Linear k ∧ F.Faithful ∧
    PreservesFiniteLimits F ∧ PreservesFiniteColimits F

/-- Two `k`-linear monoidal categories are tensor equivalent when some tensor functor from
the first to the second is an equivalence of categories.

Convention: Definition 2.4.1 is for monoidal categories with no linear structure; on `k`-linear ones the equivalence is taken `k`-linear, the standard choice (Müger I p.6: equivalences of `k`-linear categories are `k`-linear; EGNO 4.2.5: tensor functors are); it is then faithful and exact.

See more: egno-tensor-categories p.47, egno-tensor-categories p.83, muger-subfactors-categories-i p.6 -/
def IsTensorEquivalent (k : Type w) [Field k]
    (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D] :
    Prop :=
  ∃ (F : C ⥤ D) (_ : F.Monoidal), IsTensorFunctor k F ∧ F.IsEquivalence

/-- Two braided `k`-linear monoidal categories are braided equivalent when some braided
tensor functor from the first to the second is an equivalence of categories.

Convention: Definition 8.1.7 is for braided monoidal categories with no linear structure; on `k`-linear ones the equivalence is taken `k`-linear, the standard choice (Müger I p.6: equivalences of `k`-linear categories are `k`-linear; EGNO 4.2.5: tensor functors are); it is then faithful and exact.

See more: egno-tensor-categories p.213, egno-tensor-categories p.83, muger-subfactors-categories-i p.6 -/
def IsBraidedEquivalent (k : Type w) [Field k]
    (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory C] [BraidedCategory D] : Prop :=
  ∃ (F : C ⥤ D) (_ : F.Braided), IsTensorFunctor k F ∧ F.IsEquivalence

end TensorCat
