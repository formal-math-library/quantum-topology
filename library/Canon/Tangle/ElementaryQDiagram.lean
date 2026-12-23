/-
The elementary q-tangle diagrams of Le–Murakami (universal Vassiliev–Kontsevich invariant, §3):
a crossing, a cup, a cap, or a change of parentheses over parallel strands.
-/
import Canon.Tangle.ElementaryDiagram
import Canon.Tangle.DiagramEquivalence
import Canon.Tangle.QTangleProduct

/-!
# Elementary q-tangle diagrams

A q-tangle diagram carries a non-associative word in the symbols `+` and `-` on each of its two
boundary lines. The elementary q-tangle diagrams are the pieces of which q-tangle diagrams are
products. In three of the four families the diagram is an elementary tangle diagram, with one
crossing, one cup or one cap between vertical strands, and the two letters of its two special
strands stand together as a subword `v` of a word `w`. In the fourth family the diagram consists
of vertical strands only, and the two words differ by moving one pair of parentheses.

A word with a marked subword is given by a tree `t` and the place `i` of one of its leaves,
counted from `0`: the word is `NonAssocWord.substAt v t i`, the tree `t` with `v` in the place of
that leaf, and the letter that `t` carries at the leaf plays no role. The words obtained from it
by removing `v`, or by putting another word in its place, are `NonAssocWord.substAt 1 t i` and
`NonAssocWord.substAt v' t i`.

Each tangle diagram of the list has a standard model, in a strip of height `1` in which
neighbouring places are at distance `1`, and its standard drawings are the models after a
rescaling of the strip, of the kinds in `TangleB.IsElementaryDiagram`. Tangle diagrams are regarded up to
the equivalence `TangleB.DiagramEquivalent`, so a q-tangle diagram is elementary when its tangle
diagram is equivalent to a standard drawing and it carries the two words of that drawing.

## Main definition

* `TangleB.QDiagram.IsElementary D`: the q-tangle diagram `D` is elementary. The four families
  of standard drawings are `TangleB.QDiagram.IsX` (the diagrams `X⁺_{w,v}` and `X⁻_{w,v}`),
  `TangleB.QDiagram.IsY` (`Y_{w,v}`), `TangleB.QDiagram.IsYInv` (`Y⁻¹_{w,v}`) and
  `TangleB.QDiagram.IsT` (`T⁺_{w₁,w₂,w₃,w}` and `T⁻_{w₁,w₂,w₃,w}`), each with its strings
  directed in any way.
-/

namespace TangleB

/-- The tangle `T` is the standard model of the trivial diagram over the word of signs `l`: it
has the box and the oriented image of the vertical strands `TangleB.strands l`, one straight
strand for each letter of `l`, directed downwards where the letter is `true`, in the strip of
height `1`. Only the oriented image of `T` counts, in any numbering of its arcs. No tangle is
such a model for the empty word. -/
def IsStrandsDiagram (l : List Bool) {a c : ℕ} (T : TangleB a c) : Prop :=
  T.width = l.length ∧ T.height = 1 ∧ T.orientedCarrier = (strands l).orientedCarrier

namespace QDiagram

open NonAssocWord

variable {a c : ℕ}

/-- The q-tangle diagram `D` is a standard drawing of `X⁺_{w,v}`, for `pos = true`, or of
`X⁻_{w,v}`, for `pos = false`, with its strings directed in some way. Here `v` is a subword of two
letters of `w`, standing in the place of the leaf `i` of the tree `t`. The tangle diagram is
`X⁺_{k,n}` or `X⁻_{k,n}`, where `n` is the number of letters of `w` and the two strings that cross
are those of the two letters of `v`: the strings `k = i + 1` and `k + 1`, counted from the left and
from `1`. It is the image of a standard model `M` under a rescaling of strips. Both boundary lines
carry `w`, with the signs of the strings: if the letters of `v` on the top line are `x` and `y`,
those on the bottom line are `y` and `x`, since the two strings change places. For such a diagram
`i` is the place of a leaf of `t`. -/
def IsX (pos : Bool) (t : FreeMagma Bool) (i : ℕ) (D : QDiagram a c) : Prop :=
  (∃ M : TangleB a c, M.IsRescaling D.tangle ∧
      TangleB.IsXDiagram pos (i + 1) (t.length + 1) M) ∧
    ∃ x y : Bool, D.topParen = substAt (of x * of y) t i ∧ D.botParen = substAt (of y * of x) t i

/-- The q-tangle diagram `D` is a standard drawing of `Y_{w,v}` with its strings directed in some
way. Here `v` is a subword of two letters of `w`, standing in the place of the leaf `i` of the tree
`t`, and its two letters are opposite signs. The tangle diagram is `U_{k,n}`, where `n` is the
number of letters of `w`: one string with a local minimum joins the end points of the two letters of
`v` on the top line, the points `k = i + 1` and `k + 1`. It is the image of a standard model `M`
under a rescaling of strips. The top line carries `w` and the bottom line carries `w` with `v`
removed. For such a diagram `i` is the place of a leaf of `t`. -/
def IsY (t : FreeMagma Bool) (i : ℕ) (D : QDiagram a c) : Prop :=
  (∃ M : TangleB a c, M.IsRescaling D.tangle ∧ TangleB.IsUDiagram (i + 1) (t.length + 1) M) ∧
    ∃ x : Bool, D.topParen = substAt (of x * of (!x)) t i ∧ D.botParen = substAt 1 t i

/-- The q-tangle diagram `D` is a standard drawing of `Y⁻¹_{w,v}` with its strings directed in some
way. Here `v` is a subword of two letters of `w`, standing in the place of the leaf `i` of the tree
`t`, and its two letters are opposite signs. The tangle diagram is `V_{k,n}`, where `n` is the
number of letters of `w`: one string with a local maximum joins the end points of the two letters of
`v` on the bottom line, the points `k = i + 1` and `k + 1`. It is the image of a standard model `M`
under a rescaling of strips. The bottom line carries `w` and the top line carries `w` with `v`
removed. For such a diagram `i` is the place of a leaf of `t`. -/
def IsYInv (t : FreeMagma Bool) (i : ℕ) (D : QDiagram a c) : Prop :=
  (∃ M : TangleB a c, M.IsRescaling D.tangle ∧ TangleB.IsVDiagram (i + 1) (t.length + 1) M) ∧
    ∃ x : Bool, D.botParen = substAt (of x * of (!x)) t i ∧ D.topParen = substAt 1 t i

/-- The q-tangle diagram `D` is a standard drawing of `T⁺_{w₁,w₂,w₃,w}`, for `pos = true`, or of
`T⁻_{w₁,w₂,w₃,w}`, for `pos = false`, with its strings directed in some way. Here `w₁`, `w₂` and
`w₃` are non-empty words, and `((w₁ w₂) w₃)` is a subword of `w`, standing in the place of the leaf
`i` of the tree `t`. The tangle diagram is trivial: as many vertical strings as `w` has letters, the
image of a standard model `M` under a rescaling of strips. One boundary line carries `w` and the
other carries `w` with `((w₁ w₂) w₃)` replaced by `(w₁ (w₂ w₃))`: in `T⁺` the bottom line carries
`w`, and in `T⁻` the top line does. -/
def IsT (pos : Bool) (w₁ w₂ w₃ t : FreeMagma Bool) (i : ℕ) (D : QDiagram a c) : Prop :=
  i < t.length ∧
    (∃ (l : List Bool) (M : TangleB a c), M.IsRescaling D.tangle ∧ IsStrandsDiagram l M) ∧
    (if pos then D.botParen else D.topParen) =
      substAt ((w₁ * w₂ * w₃ : FreeMagma Bool) : WithOne (FreeMagma Bool)) t i ∧
    (if pos then D.topParen else D.botParen) =
      substAt ((w₁ * (w₂ * w₃) : FreeMagma Bool) : WithOne (FreeMagma Bool)) t i

/-- The q-tangle diagram `D` is an **elementary q-tangle diagram**: with its strings directed in
some way and the signs on its boundary lines read off these directions, it is one of the
following. Tangle diagrams are taken up to equivalence: an isotopy of the plane that maps every
horizontal line to itself, a rescaling of the plane, and another choice of the tangle in generic
position that records a diagram do not affect the property. The letters `w`, `v`, `w₁`, `w₂`,
`w₃` stand for non-associative words, and `v` or `((w₁ w₂) w₃)` is a subword of `w` at a chosen
place.

* `X⁺_{w,v}` or `X⁻_{w,v}`, where `v` has two letters. The two strings of the letters of `v`
  cross once and all other strings are vertical; both boundary lines carry `w`. When the two
  strings that cross are directed downwards, the crossing of `X⁺_{w,v}` is positive and that of
  `X⁻_{w,v}` negative.
* `Y_{w,v}`, where `v` has two letters of opposite signs. One string with a local minimum joins
  the two end points of the letters of `v` on the top line and all other strings are vertical;
  the top line carries `w` and the bottom line carries `w` with `v` removed.
* `Y⁻¹_{w,v}`, where `v` has two letters of opposite signs. One string with a local maximum
  joins the two end points of the letters of `v` on the bottom line and all other strings are
  vertical; the bottom line carries `w` and the top line carries `w` with `v` removed.
* `T⁺_{w₁,w₂,w₃,w}` or `T⁻_{w₁,w₂,w₃,w}`, where `w₁`, `w₂`, `w₃` are non-empty. The tangle
  diagram is trivial, with one vertical string for each letter of `w`. In `T⁺` the bottom line
  carries `w` and the top line carries `w` with `((w₁ w₂) w₃)` replaced by `(w₁ (w₂ w₃))`; in
  `T⁻` the two lines are exchanged.

The standard drawings of the four families are the relations `TangleB.QDiagram.IsX`,
`TangleB.QDiagram.IsY`, `TangleB.QDiagram.IsYInv` and `TangleB.QDiagram.IsT`: the tangle is the
image of a standard model, drawn in the strip of height `1` with neighbouring strings at
distance `1`, under a rescaling `(x, y, z) ↦ (f x, y, g z)` of strips. The diagram `D` is
elementary when it carries the two words of a standard drawing `E` and its tangle diagram is
equivalent to that of `E` in the sense of `TangleB.DiagramEquivalent`.

See more: le-murakami-universal-vk p.6
See more: le-murakami-universal-vk p.7
See more: le-murakami-universal-vk p.6
See more: le-murakami-universal-vk p.7
Convention: a word `w` with a marked subword is `NonAssocWord.substAt v t i`, the tree `t` with `v` in the place of its leaf `i`, counted from `0`; the directions of the strings are arbitrary from the start, the signs of the words being those of the tangle.
Convention: a tangle diagram is taken up to the equivalence `TangleB.DiagramEquivalent` and recorded by any tangle in generic position over it; the diagrams of the list are drawn as rescaled standard models of `TangleB.IsXDiagram`, `TangleB.IsUDiagram`, `TangleB.IsVDiagram` and `TangleB.strands`. -/
def IsElementary (D : QDiagram a c) : Prop :=
  ∃ (t : FreeMagma Bool) (i : ℕ) (E : QDiagram a c),
    ((∃ pos : Bool, E.IsX pos t i) ∨ E.IsY t i ∨ E.IsYInv t i ∨
      ∃ (pos : Bool) (w₁ w₂ w₃ : FreeMagma Bool), E.IsT pos w₁ w₂ w₃ t i) ∧
    E.tangle.DiagramEquivalent D.tangle ∧ D.topParen = E.topParen ∧ D.botParen = E.botParen

end QDiagram

end TangleB
