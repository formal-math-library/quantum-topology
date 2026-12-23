/-
The words of signs on the top and bottom boundary lines of a tangle, after Le–Murakami, The
universal Vassiliev–Kontsevich invariant for framed oriented links, §3, for the tangles in a box of
`Canon.Tangle.Basic`.

Main declarations: `TangleB.topWord`, `TangleB.botWord`.
-/
import Canon.Tangle.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex

open Set

namespace TangleB

variable {a c : ℕ}

/-- The end points of the arcs: `(i, false)` stands for the initial point `arc i 0` and
`(i, true)` for the final point `arc i 1`. -/
def endPoint (T : TangleB a c) (e : Fin a × Bool) : ℝ × ℝ × ℝ :=
  T.arc e.1 (if e.2 then 1 else 0)

/-- The end point `e` lies on the top face `z = height` of the box. -/
def IsTopEnd (T : TangleB a c) (e : Fin a × Bool) : Prop :=
  (T.endPoint e).2.2 = T.height

open Classical in
/-- The sign of an end point: `true`, the symbol `+`, when the oriented tangle points downwards
there (an initial point on the top face or a final point on the bottom face), and `false`, the
symbol `-`, when it points upwards. -/
noncomputable def endSign (T : TangleB a c) (e : Fin a × Bool) : Bool :=
  xor e.2 (decide (T.IsTopEnd e))

open Classical in
/-- The signs of the end points on one face of the box, read from left to right, that is, by
increasing `x`-coordinate: on the top face for `top = true`, on the bottom face otherwise. -/
noncomputable def faceWord (T : TangleB a c) (top : Bool) : List Bool :=
  (((Finset.univ.filter fun e : Fin a × Bool => T.IsTopEnd e ↔ top = true).image
    fun e => toLex ((T.endPoint e).1, T.endSign e)).sort).map fun p => (ofLex p).2

/-- The word of signs on the top boundary line of a tangle: its end points on the top face are
read from left to right, and an end point contributes `true` (the symbol `+`) when the tangle is
directed downwards there and `false` (the symbol `-`) when it is directed upwards.

See more: le-murakami-universal-vk p.6
See more: cdm-vassiliev-book p.28
Convention: `true` is the symbol + and `false` the symbol -; the tangle counts as directed downwards at an initial point on the top face, which is where its tangent vector points when it is not horizontal, and upwards at a final point there; the word is read by increasing `x`.
-/
noncomputable def topWord (T : TangleB a c) : List Bool :=
  T.faceWord true

/-- The word of signs on the bottom boundary line of a tangle: its end points on the bottom face
are read from left to right, with `true` (the symbol `+`) for an end point where the tangle is
directed downwards and `false` (the symbol `-`) where it is directed upwards.

See more: le-murakami-universal-vk p.6
See more: cdm-vassiliev-book p.28
Convention: `true` is the symbol + and `false` the symbol -; the tangle counts as directed downwards at a final point on the bottom face, which is where its tangent vector points when it is not horizontal, and upwards at an initial point there; the word is read by increasing `x`.
-/
noncomputable def botWord (T : TangleB a c) : List Bool :=
  T.faceWord false

end TangleB
