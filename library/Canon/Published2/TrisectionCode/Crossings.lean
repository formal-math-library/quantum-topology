/-
The crossings of a trisection datum, for all three pairs of colours together.
-/
import Canon.Trisection.Code

/-!
# The crossings of a trisection datum

A trisection datum `Trisection.Code g` has one set of crossings for each of the three pairs of
colours and one system of lists for each colour. Here the three sets are joined, and the lists of
the three colours become one function, so that statements can be made for any colour. The colours
`α`, `β`, `κ` have the numbers `0`, `1`, `2`, and `c + 1` is the colour after `c` in the cyclic
order `α ≺ β ≺ κ ≺ α`.

## Main definitions

* `Published2.TrisectionCode.Crossing D`: the crossings of the datum `D`.
* `Published2.TrisectionCode.sign D x`: the sign of a crossing.
* `Published2.TrisectionCode.crossings D c i`: the crossings on the curve `i` of the colour `c`.
-/

open Trisection

namespace Published2.TrisectionCode

/-- The Boolean equality of a sum type is equality. -/
theorem lawfulBEq_sum {X Y : Type*} [BEq X] [BEq Y] [LawfulBEq X] [LawfulBEq Y] :
    LawfulBEq (X ⊕ Y) where
  eq_of_beq {x y} h := by
    cases x <;> cases y <;> first | exact congrArg _ (eq_of_beq h) | cases h
  rfl {x} := match x with
    | .inl x => beq_self_eq_true x
    | .inr x => beq_self_eq_true x

variable {g : ℕ}

/-- The crossings of a trisection datum: those of `α`- with `β`-curves, of `β`- with `κ`-curves and
of `κ`- with `α`-curves. -/
abbrev Crossing (D : Code g) : Type :=
  Fin D.numAB ⊕ Fin D.numBC ⊕ Fin D.numCA

/-- The sign of a crossing of a trisection datum. -/
def sign (D : Code g) : Crossing D → ℤˣ :=
  Sum.elim D.signAB (Sum.elim D.signBC D.signCA)

/-- The crossings on the curve `i` of the colour `c` of a trisection datum, in order. -/
def crossings (D : Code g) (c : Fin 3) (i : Fin g) : List (Crossing D) :=
  match c with
  | 0 => (D.curveA i).map (Sum.map id Sum.inr)
  | 1 => (D.curveB i).map (Sum.map id Sum.inl)
  | 2 => (D.curveC i).map Sum.inr

end Published2.TrisectionCode
