import Canon.AlgebraicTopology.FactorizationHomology.Interval
import Canon.AlgebraicTopology.FactorizationHomology.Interval.Sanity
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.Algebra.Group.TypeTags.Basic

open CategoryTheory MonoidalCategory MonObj MonoidalOpposite AssocRL

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.FactorizationHomology.Interval

/-- The monoid `(ℤ, +)` as a monoid object of `(Type, ×)`. -/
def intMon : Mon Type :=
  MonTypeEquivalenceMon.inverse.obj (MonCat.of (Multiplicative ℤ))

/-- The regular `Assoc^RL`-algebra `(ℤ; ℤ, ℤ)` in `(Type, ×)`: the monoid `(ℤ, +)` acting on
itself on the right and on the left, with the nullary operations `1 → P`, `1 → Q` its unit.
See more: Ayala–Francis, A factorization homology primer, Definition 3.19 (p. 19). -/
def regularInt : Alg Type where
  alg := intMon
  right := Mod.regular (C := Typeᴹᵒᵖ) (mop intMon.X)
  left := Mod.regular intMon.X
  rightUnit := η[intMon.X]
  leftUnit := η[intMon.X]

/-- The left action of `regularInt` is addition in `ℤ`. -/
theorem regularInt_left_smul (a b : Multiplicative ℤ) :
    γ[regularInt.alg.X, regularInt.left.X] (a, b) = a * b :=
  rfl

/-- The nullary operation `1 → Q` of `regularInt` picks `0 ∈ ℤ`. -/
theorem regularInt_leftUnit : regularInt.leftUnit PUnit.unit = Multiplicative.ofAdd (0 : ℤ) :=
  rfl

end QT.Witnesses.AlgebraicTopology.FactorizationHomology.Interval

