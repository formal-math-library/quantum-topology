/-
The braids and the twisted ribbons of the category of framed tangles, from which its braiding
and its twist are built.

`TangleB.FT.braid` is the braid in which the strands of one word cross the strands of another,
built from the crossings of two strands; `TangleB.FT.twistHom` is the ribbon with one full turn
on the strands of a word, built from the full turn of one strand.
-/
import Canon.Tangle.FramedMonoidal
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

open CategoryTheory MonoidalCategory

namespace TangleB

namespace FT

/-- The class of the braid in which one strand of sign `s` crosses the strands of the word `w`
from their left to their right, in front of them when `p` holds and behind them otherwise: the
strand crosses the letters of `w` one after the other, each time by the crossing of two
strands. -/
noncomputable def strandBraid (p s : Bool) : (w : List Bool) → (of [s] ⊗ of w ⟶ of w ⊗ of [s])
  | [] => (ρ_ (of [s])).hom ≫ (λ_ (of [s])).inv
  | t :: w => (α_ (of [s]) (of [t]) (of w)).inv ≫
      (FramedHom.crossing p s t : of [s] ⊗ of [t] ⟶ of [t] ⊗ of [s]) ▷ of w ≫
      (α_ (of [t]) (of [s]) (of w)).hom ≫ of [t] ◁ strandBraid p s w ≫
      (α_ (of [t]) (of w) (of [s])).inv

/-- The class of the braid in which the strands of the word `v` cross the strands of the word
`w` from their left to their right, in front of them when `p` holds and behind them otherwise:
the strands of `v` cross the strands of `w` one after the other, the last strand of `v`
first. -/
noncomputable def braid (p : Bool) : (v w : List Bool) → (of v ⊗ of w ⟶ of w ⊗ of v)
  | [], w => (λ_ (of w)).hom ≫ (ρ_ (of w)).inv
  | s :: v, w => (α_ (of [s]) (of v) (of w)).hom ≫ of [s] ◁ braid p v w ≫
      (α_ (of [s]) (of w) (of v)).inv ≫ strandBraid p s w ▷ of v ≫
      (α_ (of w) (of [s]) (of v)).hom

/-- The class of the straight ribbon with one full turn, an endomorphism of the generating
object `[true]`. -/
noncomputable def fullTwist : of [true] ⟶ of [true] :=
  FramedHom.mk FramedTangleB.fullTwist
    ⟨TangleB.strands_botWord [true], TangleB.strands_topWord [true]⟩

/-- The twisted ribbon on one strand. On the strand directed downwards it is the class of the
straight ribbon with one full turn. On the strand directed upwards it is the dual of that
class, the same ribbon turned around by a cup and a cap:
`[false] ⟶ [false, true, false] ⟶ [false, true, false] ⟶ [false]`. -/
noncomputable def strandTwist : (s : Bool) → (of [s] ⟶ of [s])
  | true => fullTwist
  | false => (ρ_ (of [false])).inv ≫
      of [false] ◁ (FramedHom.cup true : 𝟙_ FT ⟶ of [true] ⊗ of [false]) ≫
      of [false] ◁ fullTwist ▷ of [false] ≫
      (α_ (of [false]) (of [true]) (of [false])).inv ≫
      (FramedHom.cap true : of [false] ⊗ of [true] ⟶ 𝟙_ FT) ▷ of [false] ≫
      (λ_ (of [false])).hom

/-- The twisted ribbon on the strands of a word: on the empty word it is the identity, and on
`s :: v` it is the double crossing of the first strand with the others, followed by the twisted
ribbon on the first strand beside the twisted ribbon on the others. -/
noncomputable def twistHom : (v : List Bool) → (of v ⟶ of v)
  | [] => 𝟙 (of [])
  | s :: v => braid true [s] v ≫ braid true v [s] ≫ (strandTwist s ⊗ₘ twistHom v)

end FT

end TangleB
