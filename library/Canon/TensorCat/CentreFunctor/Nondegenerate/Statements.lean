/-
The Drinfeld centre of an indecomposable multifusion category.
-/
import Canon.TensorCat.Centralizer
import Canon.TensorCat.DrinfeldCenter
import Canon.TensorCat.IndecomposableMultifusion
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The Drinfeld centre of an indecomposable multifusion category is nondegenerate

* `TensorCat.drinfeldCenter_isFusion_and_hasTrivialMugerCenter`: the Drinfeld centre of an
  indecomposable multifusion category over an algebraically closed field of characteristic zero
  is a braided fusion category with trivial Müger centre.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

/-- **The centre of an indecomposable multifusion category is nondegenerate.** For a nonzero
indecomposable multifusion category `C` over an algebraically closed field of characteristic
zero, the unit object of the Drinfeld centre `Z(C)` is simple, `Z(C)` with the `k`-linear
structure inherited from `C` and the braiding given by the half-braidings is a braided fusion
category, and its Müger centre is trivial.

Catalogue: qt-thm-w-the-drinfeld-centre-of-an-indecomposable-multifu
First proved or stated (we believe): Müger (2003), From subfactors to categories and topology II [spherical fusion case]; Etingof, Nikshych, Ostrik (2004), An analogue of Radford's S^4 formula for finite tensor categories [the centre is factorizable]; Kong, Zheng (2015), The center functor is fully faithful [indecomposable multifusion case]. -/
theorem drinfeldCenter_isFusion_and_hasTrivialMugerCenter
    (hC : IsIndecomposableMultifusion k C) :
    (∃ (_ : Preadditive (DrinfeldCenter C)) (_ : Linear k (DrinfeldCenter C)),
        DrinfeldCenter.IsInherited k C) ∧
      ∀ [Preadditive (DrinfeldCenter C)] [Linear k (DrinfeldCenter C)],
        DrinfeldCenter.IsInherited k C →
          Simple (𝟙_ (DrinfeldCenter C)) ∧ IsFusion k (DrinfeldCenter C) ∧
            HasTrivialMugerCenter (DrinfeldCenter C) :=
  sorry

end TensorCat
