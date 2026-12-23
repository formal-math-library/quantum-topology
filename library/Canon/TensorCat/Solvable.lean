/-
Weakly group-theoretical and solvable fusion categories.
-/
import Canon.TensorCat.Basic
import Canon.TensorCat.Morita
import Canon.TensorCat.Nilpotent

/-!
# Weakly group-theoretical and solvable fusion categories

* `TensorCat.IsWeaklyGroupTheoretical k C`: `C` is a fusion category that is categorically
  Morita equivalent to a nilpotent fusion category.
* `TensorCat.IsSolvable k C`: `C` is a fusion category that is categorically Morita
  equivalent to a cyclically nilpotent fusion category.

The solvability of a group is Mathlib's `Group.IsSolvable`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

/-- A `k`-linear monoidal category `C` is weakly group-theoretical when it is a fusion
category over `k` that is categorically Morita equivalent to a nilpotent fusion category `D`.

Convention: the nilpotent fusion category `D` is taken in the universes of `C`.

See more: egno-tensor-categories p.306; eno-weakly-group-theoretical p.1 -/
def IsWeaklyGroupTheoretical (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] : Prop :=
  IsFusion k C ∧ ∃ (D : Type u) (_ : Category.{v} D) (_ : Preadditive D) (_ : Linear k D)
    (_ : MonoidalCategory D),
    IsFusion k D ∧ IsNilpotent k D ∧ IsMoritaEquivalent k C D

/-- A `k`-linear monoidal category `C` is solvable when it is a fusion category over `k` that
is categorically Morita equivalent to a cyclically nilpotent fusion category `D`.

Convention: the cyclically nilpotent fusion category `D` is taken in the universes of `C`.

See more: egno-tensor-categories p.306; eno-weakly-group-theoretical p.1 -/
def IsSolvable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] : Prop :=
  IsFusion k C ∧ ∃ (D : Type u) (_ : Category.{v} D) (_ : Preadditive D) (_ : Linear k D)
    (_ : MonoidalCategory D),
    IsFusion k D ∧ IsCyclicallyNilpotent k D ∧ IsMoritaEquivalent k C D

end TensorCat
