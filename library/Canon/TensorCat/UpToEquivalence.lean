/-
Fusion and group-theoretical categories up to tensor equivalence.
-/
import Canon.TensorCat.Basic
import Canon.TensorCat.Functor
import Canon.TensorCat.GroupTheoretical

/-!
# Fusion categories up to tensor equivalence

* `TensorCat.IsFusionUpToEquivalence k D`: the `k`-linear monoidal category `D` is tensor
  equivalent to a fusion category over `k`.
* `TensorCat.IsGroupTheoreticalUpToEquivalence k D`: the `k`-linear monoidal category `D` is
  tensor equivalent to a group-theoretical fusion category over `k`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

/-- The `k`-linear monoidal category `D` is *fusion up to equivalence* when some fusion category
`F` over the field `k` admits a `k`-linear monoidal equivalence with `D`: a `k`-linear functor
from `D` to `F` that is an equivalence of categories and carries a monoidal structure.

See more: standard textbooks
Convention: the fusion category `F` is taken in the universes of `D`. -/
def IsFusionUpToEquivalence (k : Type w) [Field k]
    (D : Type u) [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D] : Prop :=
  ∃ (F : Type u) (_ : Category.{v} F) (_ : Preadditive F) (_ : Linear k F)
    (_ : MonoidalCategory F), IsFusion k F ∧ IsTensorEquivalent k D F

/-- The `k`-linear monoidal category `D` is *group-theoretical up to equivalence* when some
group-theoretical fusion category `F` over the field `k` admits a `k`-linear monoidal
equivalence with `D`: a `k`-linear functor from `D` to `F` that is an equivalence of categories
and carries a monoidal structure.

See more: standard textbooks
Convention: the group-theoretical fusion category `F` is taken in the universes of `D`. -/
def IsGroupTheoreticalUpToEquivalence (k : Type w) [Field k]
    (D : Type u) [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D] : Prop :=
  ∃ (F : Type u) (_ : Category.{v} F) (_ : Preadditive F) (_ : Linear k F)
    (_ : MonoidalCategory F), IsGroupTheoretical k F ∧ IsTensorEquivalent k D F

end TensorCat
