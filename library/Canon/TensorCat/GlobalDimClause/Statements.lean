/-
The global dimension of the centre, as a square of a global dimension.
-/
import Canon.TensorCat.Basic
import Canon.TensorCat.DrinfeldCenter.Rigid
import Canon.TensorCat.GlobalDim
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# A square root of the dimension of the centre

* `TensorCat.exists_globalDim_and_sq_drinfeldCenter`: the global dimension of a fusion category
  squares to the global dimension of its Drinfeld centre, with the inherited structures.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- **Dimension of the centre.** For a fusion category `C` over an algebraically closed field
of characteristic zero, its Drinfeld centre, with the monoidal, additive and linear structures
and the duals it inherits (`DrinfeldCenter.IsInherited`), is fusion, and some scalar `x` is at
once the global dimension of `C` and a square root of the global dimension of the centre.
Both global dimensions are sums of squared norms, so no pivotal structure enters.

Catalogue: qt-thm-w-ref-close-globaldimclause -/
theorem exists_globalDim_and_sq_drinfeldCenter (k : Type w) [Field k] [IsAlgClosed k]
    [CharZero k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [IsFusion k C] :
    DrinfeldCenter.IsInherited k C ∧ IsFusion k (DrinfeldCenter C) ∧
      ∃ x : k, globalDim k C = x ∧ globalDim k (DrinfeldCenter C) = x ^ 2 :=
  sorry

end TensorCat
