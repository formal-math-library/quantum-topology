import Canon.CategoryTheory.Monoidal.Fusion.SixJSymbol
import Canon.CategoryTheory.Monoidal.Fusion.SixJSymbol.Sanity
import Mathlib.Algebra.Star.Basic


namespace QT.Witnesses.CategoryTheory.Monoidal.Fusion.SixJSymbol

open FusionRule CategoryTheory.SixJSymbolSanity

def semionCocycle (x y z : Multiplicative (ZMod 2)) : ℤ :=
  if x = t ∧ y = t ∧ z = t then -1 else 1

theorem semionCocycle_cocycle (a b c d : Multiplicative (ZMod 2)) :
    semionCocycle b c d * semionCocycle a (b * c) d * semionCocycle a b c =
      semionCocycle (a * b) c d * semionCocycle a b (c * d) := by
  revert a b c d; decide

theorem semionCocycle_unitary (a b c : Multiplicative (ZMod 2)) :
    star (semionCocycle a b c) * semionCocycle a b c = 1 := by
  revert a b c; decide

theorem isUnitaryAssociativity_semion :
    IsUnitaryAssociativity (groupRule (Multiplicative (ZMod 2))) (groupSixj semionCocycle) :=
  isUnitaryAssociativity_groupSixj semionCocycle semionCocycle_cocycle semionCocycle_unitary

theorem semionCocycle_ne_one : semionCocycle t t t ≠ 1 := by decide

end QT.Witnesses.CategoryTheory.Monoidal.Fusion.SixJSymbol
