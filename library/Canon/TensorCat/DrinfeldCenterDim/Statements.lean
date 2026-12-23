/-
The global dimension of the Drinfeld centre of a fusion category.
-/
import Canon.TensorCat.Basic
import Canon.TensorCat.DrinfeldCenter.Rigid
import Canon.TensorCat.GlobalDim
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The dimension of the Drinfeld centre

The Drinfeld centre of a fusion category over an algebraically closed field of characteristic
zero is a fusion category whose global dimension is the square of the global dimension of the
category: `TensorCat.globalDim_drinfeldCenter`.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- **The dimension of the Drinfeld centre.** Let `C` be a fusion category over an
algebraically closed field `k` of characteristic zero. The Drinfeld centre of `C` has an
additive structure and a `k`-linear structure inherited from `C`, in which sums and scalar
multiples of morphisms of the centre are those of `C`
(`TensorCat.DrinfeldCenter.IsInherited`), and with every such pair of structures, and the
duals that it inherits from `C`, it is a fusion category over `k` whose global dimension is
the square of the global dimension of `C`. No pivotal structure on `C` is used: the global
dimension is the sum of the squared norms of the simple objects.

Catalogue: qt-prop-dim-z-c-dim-c-2
First proved or stated (we believe): Izumi (2000), The structure of sectors associated with Longo–Rehren inclusions I [subfactor setting]; Müger (2003), From subfactors to categories and topology II [spherical case]; Etingof, Nikshych, Ostrik (2005), On fusion categories [general case]. -/
theorem globalDim_drinfeldCenter (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [IsFusion k C] :
    (∃ (_ : Preadditive (DrinfeldCenter C)) (_ : Linear k (DrinfeldCenter C)),
        DrinfeldCenter.IsInherited k C) ∧
      ∀ [Preadditive (DrinfeldCenter C)] [Linear k (DrinfeldCenter C)],
        DrinfeldCenter.IsInherited k C →
          IsFusion k (DrinfeldCenter C) ∧
            globalDim k (DrinfeldCenter C) = globalDim k C ^ 2 :=
  sorry

end TensorCat
