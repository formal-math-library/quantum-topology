/-
Ind-completions, finite semisimple categories in the presentable setting, and functors
that preserve compact objects.
-/
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Presentable.Finite
import Canon.TensorCat.Basic

/-!
# Ind-completions and finite semisimple presentable categories

* `PrTensor.IsIndCompletion I`: the functor `I : M₀ ⥤ M` exhibits `M` as the ind-completion
  of `M₀`.
* `PrTensor.IsFiniteSemisimple k M`: `M` is the ind-completion of a finite semisimple
  `k`-linear category.
* `PrTensor.PreservesCompactObjects F`: `F` sends compact objects to compact objects.
-/

namespace PrTensor

open CategoryTheory CategoryTheory.Limits

universe u

/-- A functor `I : M₀ ⥤ M` exhibits `M` as the ind-completion of `M₀` when it is fully
faithful, its values are compact objects, `M` has small filtered colimits, and every object
of `M` is the colimit of a small filtered diagram of values of `I`.

See more: standard textbooks -/
structure IsIndCompletion {M₀ : Type (u + 1)} [Category.{u} M₀] {M : Type (u + 1)}
    [Category.{u} M] (I : M₀ ⥤ M) : Prop where
  full : I.Full
  faithful : I.Faithful
  isFinitelyPresentable_obj (X : M₀) : IsFinitelyPresentable.{u} (I.obj X)
  hasFilteredColimits : HasFilteredColimitsOfSize.{u, u} M
  exists_isColimit (Y : M) : ∃ (J : Type u) (_ : SmallCategory J) (_ : IsFiltered J)
    (F : J ⥤ M₀) (c : Cocone (F ⋙ I)), Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ Y)

/-- A `k`-linear category is finite semisimple, in the presentable setting, when it is the
ind-completion of a finite semisimple `k`-linear category: some `k`-linear functor from a
finite semisimple `k`-linear abelian category exhibits it as the ind-completion.

See more: brochier-jordan-snyder-dualizability p.49 -/
class IsFiniteSemisimple (k : Type u) [Field k] (M : Type (u + 1)) [Category.{u} M]
    [Preadditive M] [Linear k M] : Prop where
  exists_isIndCompletion : ∃ (M₀ : Type (u + 1)) (_ : Category.{u} M₀) (_ : Preadditive M₀)
    (_ : Linear k M₀) (I : M₀ ⥤ M) (_ : I.Additive),
    TensorCat.IsFiniteAbelian k M₀ ∧ TensorCat.IsSemisimple M₀ ∧ I.Linear k ∧
      IsIndCompletion I

/-- A functor preserves compact objects when it sends each compact object, that is each
finitely presentable object, to a compact object.

See more: brochier-jordan-snyder-dualizability p.23 -/
def PreservesCompactObjects {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)}
    [Category.{u} D] (F : C ⥤ D) : Prop :=
  ∀ X : C, IsFinitelyPresentable.{u} X → IsFinitelyPresentable.{u} (F.obj X)

end PrTensor
