import Canon.TensorCat.GlobalDim
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Statements on the global dimension of a fusion category
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- **Nonvanishing of the global dimension** (Etingof, Nikshych, Ostrik). The global dimension
of a fusion category over an algebraically closed field of characteristic zero is not zero.

Catalogue: qt-thm-etingof-nikshych-ostrik-fusion-categories-over-an-algebraica
First proved or stated (we believe): Etingof, Nikshych, Ostrik (2005), On fusion categories. -/
theorem globalDim_ne_zero (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
    [IsFusion k C] : globalDim k C ≠ 0 := sorry

end TensorCat
