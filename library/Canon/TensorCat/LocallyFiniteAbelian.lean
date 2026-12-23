/-
Locally finite abelian categories over a field.
-/
import Canon.TensorCat.Basic

/-!
# Locally finite abelian categories

`TensorCat.IsLocallyFiniteAbelian k C` says that a `k`-linear abelian category `C` is locally
finite: its spaces of morphisms are finite dimensional and its objects have finite length.
For an abelian category this is the class `TensorCat.IsLocallyFinite k C`, which is stated for
linear categories that are not yet known to be abelian.
-/

namespace TensorCat

open CategoryTheory

universe w v u

/-- A `k`-linear abelian category `C` is locally finite, or artinian, when the space of
morphisms between any two of its objects is finite dimensional over `k` and each of its
objects has finite length, that is, has a Jordan–Hölder series.

See more: egno-tensor-categories p.26
See more: egno-tensor-categories p.26 -/
def IsLocallyFiniteAbelian (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C] : Prop :=
  (∀ X Y : C, Module.Finite k (X ⟶ Y)) ∧ ∀ X : C, HasFiniteLength X

end TensorCat
