/-
Group-theoretical fusion categories.
-/
import Canon.TensorCat.Basic
import Canon.TensorCat.Invertible
import Canon.TensorCat.Morita

/-!
# Group-theoretical fusion categories

* `TensorCat.IsGroupTheoretical k C`: `C` is a fusion category that is categorically Morita
  equivalent to a pointed fusion category.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

/-- A fusion category `C` over `k` is group-theoretical when it is categorically Morita
equivalent to a pointed fusion category `D`, that is, to a fusion category in which every
simple object is invertible. That `C` is a fusion category is part of the condition.

Convention: the pointed fusion category `D` is taken in the universes of `C`.

See more: egno-tensor-categories p.304 -/
def IsGroupTheoretical (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] : Prop :=
  IsFusion k C ∧
    ∃ (D : Type u) (_ : Category.{v} D) (_ : Preadditive D) (_ : Linear k D)
      (_ : MonoidalCategory D),
      IsFusion k D ∧ IsPointed D ∧ IsMoritaEquivalent k C D

end TensorCat
