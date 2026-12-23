/-
Near-group categories: the fusion categories with exactly one class of simple objects that
are not invertible.
-/
import Canon.TensorCat.Basic
import Canon.TensorCat.Invertible
import Mathlib.CategoryTheory.Simple
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Near-group categories

A near-group category is a fusion category whose simple objects are all invertible, except
for the objects of a single isomorphism class.

* `CategoryTheory.IsNearGroup k C`: the category `C` is a near-group category over the
  algebraically closed field `k`.

The invertible objects of such a category form, up to isomorphism, a finite group `G` under
the tensor product, and the simple object `X` that is not invertible occurs in `X ⊗ X` with
a multiplicity `n`. The Tambara–Yamagami categories of a group `A` with at least two elements
are near-group categories with `G = A` and `n = 0`; the Fibonacci categories are near-group
categories with trivial `G` and `n = 1`.
-/

universe w v u

namespace CategoryTheory

open MonoidalCategory

/-- A near-group category over the algebraically closed field `k`: a fusion category over `k` in which exactly one
isomorphism class of simple objects is not invertible. That is, some simple object `X` is not
invertible, and every simple object is invertible or isomorphic to `X`.

Convention: the field `k` is algebraically closed, as in the source, but of any characteristic, where the source fixes characteristic zero.

See more: egno-tensor-categories p.340 -/
def IsNearGroup (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] : Prop :=
  TensorCat.IsFusion k C ∧ ∃ X : C, Simple X ∧ ¬ TensorCat.IsInvertible X ∧
    ∀ Y : C, Simple Y → TensorCat.IsInvertible Y ∨ Nonempty (Y ≅ X)

end CategoryTheory
