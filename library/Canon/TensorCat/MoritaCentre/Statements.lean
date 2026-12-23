/-
Morita equivalence of fusion categories and braided equivalence of their Drinfeld centres.
-/
import Canon.CategoryTheory.Monoidal.Action.Indecomposable
import Canon.TensorCat.DrinfeldCenter
import Canon.TensorCat.Functor
import Canon.TensorCat.ModuleCategory
import Canon.TensorCat.OppositeDualCategory
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The Drinfeld centre classifies fusion categories up to Morita equivalence

For fusion categories `C` and `D` over an algebraically closed field of characteristic zero,
`D` is the dual `C*_M` of `C` with respect to an indecomposable finite semisimple module
category `M` if and only if `Z(C)` and `Z(D)` are equivalent as braided linear monoidal
categories.

* `TensorCat.isBraidedEquivalent_drinfeldCenter_of_isTensorEquivalent_dual`: a dual category
  has the same centre.
* `TensorCat.exists_dual_of_isBraidedEquivalent_drinfeldCenter`: a category with the same
  centre is a dual category.

The dual category is `TensorCat.oppositeDualCat k C M`: module endofunctors with the opposite
composition, for which the dual of `C` over itself is `C`.
-/

universe w v₁ v₂ u₁ u₂ u₃

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D] [IsFusion k D]

/-- **Morita invariance of the Drinfeld centre.** Let `C` and `D` be fusion categories over an
algebraically closed field `k` of characteristic zero and `M` an indecomposable finite
semisimple `C`-module category. If `D` is equivalent, as a `k`-linear monoidal category, to the
dual category `C*_M` of module endofunctors of `M`, then there is a `k`-linear braided monoidal
equivalence between the Drinfeld centres of `C` and of `D`, for the `k`-linear structures that
these inherit from `C` and `D` (`TensorCat.DrinfeldCenter.IsInherited`: exactly one each).

Convention: in `C*_M` functors are composed in the opposite order, `F ⊗ G = G ∘ F` (ENO §2.5); for `F ⊗ G = F ∘ G` the claim is false (`M = C` gives `D = C^op`, whose centre has the reverse braiding).

Catalogue: qt-thm-w-morita-invariance-of-the-drinfeld-centre
First proved or stated (we believe): Schauenburg (2001), The monoidal center construction and bimodules; Müger (2003), From subfactors to categories and topology I; Ostrik (2003), Module categories over the Drinfeld double of a finite group. -/
theorem isBraidedEquivalent_drinfeldCenter_of_isTensorEquivalent_dual
    {M : Type u₃} [Category.{v₁} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
    [IsModuleCategory k C M] [IsFiniteAbelian k M] [IsSemisimple M]
    (hM : IsIndecomposableModuleCategory C M)
    (hD : IsTensorEquivalent k D (oppositeDualCat k C M)) :
    ∃ (_ : Preadditive (DrinfeldCenter C)) (_ : Linear k (DrinfeldCenter C))
      (_ : Preadditive (DrinfeldCenter D)) (_ : Linear k (DrinfeldCenter D)),
      DrinfeldCenter.IsInherited k C ∧ DrinfeldCenter.IsInherited k D ∧
        IsBraidedEquivalent k (DrinfeldCenter C) (DrinfeldCenter D) :=
  sorry

/-- **Braided equivalent centres force categorical Morita equivalence.** Let `C` and `D` be
fusion categories over an algebraically closed field `k` of characteristic zero. Their Drinfeld
centres inherit `k`-linear structures from `C` and `D`: such structures exist, and any ones
inherited are these (`TensorCat.DrinfeldCenter.IsInherited`). If, with these structures, the
centres are equivalent as `k`-linear braided monoidal categories, then there are an indecomposable
finite semisimple `C`-module category `M` and a `k`-linear monoidal equivalence between `D` and
the dual category `C*_M`.

Convention: in `C*_M` functors are composed in the opposite order, `F ⊗ G = G ∘ F` (ENO §2.5); with the other order the claim is false. Equivalences of `k`-linear categories are `k`-linear.

Catalogue: qt-thm-w-braided-equivalent-drinfeld-centres-force-catego
First proved or stated (we believe): Etingof, Nikshych, Ostrik (2011), Weakly group-theoretical and solvable fusion categories. -/
theorem exists_dual_of_isBraidedEquivalent_drinfeldCenter :
    ((∃ (_ : Preadditive (DrinfeldCenter C)) (_ : Linear k (DrinfeldCenter C)),
        DrinfeldCenter.IsInherited k C) ∧
      ∃ (_ : Preadditive (DrinfeldCenter D)) (_ : Linear k (DrinfeldCenter D)),
        DrinfeldCenter.IsInherited k D) ∧
    ∀ [Preadditive (DrinfeldCenter C)] [Linear k (DrinfeldCenter C)]
      [Preadditive (DrinfeldCenter D)] [Linear k (DrinfeldCenter D)],
      DrinfeldCenter.IsInherited k C → DrinfeldCenter.IsInherited k D →
      IsBraidedEquivalent k (DrinfeldCenter C) (DrinfeldCenter D) →
      ∃ (M : Type max u₁ v₁) (_ : Category.{v₁} M) (_ : Preadditive M) (_ : Linear k M)
        (_ : MonoidalLeftAction C M) (_ : IsModuleCategory k C M),
        IsFiniteAbelian k M ∧ IsSemisimple M ∧ IsIndecomposableModuleCategory C M ∧
          IsTensorEquivalent k D (oppositeDualCat k C M) :=
  sorry

end TensorCat
