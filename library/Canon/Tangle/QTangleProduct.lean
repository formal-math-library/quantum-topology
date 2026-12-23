/-
Products of q-tangle diagrams, after Le–Murakami, The universal Vassiliev–Kontsevich invariant for
framed oriented links, §3, on the tangles in a box of `Canon.Tangle.Basic`.
-/
import Canon.Tangle.Diagram
import Canon.Tangle.EndWord
import Canon.Tangle.Product
import Canon.Topology.Knot.Kontsevich.Word

/-!
# Products of q-tangle diagrams

A q-tangle diagram is a tangle diagram together with two non-associative words in the symbols
`+` and `-`, one for each of its two boundary lines: erasing the parentheses of a word gives the
sequence of signs of the diagram on that line.  Two q-tangle diagrams are multiplied when the word
on the bottom line of the first is the word on the top line of the second, parentheses included:
the first is put on top of the second, and the product keeps the top word of the first and the
bottom word of the second.

As in `Canon.Tangle.Diagram`, a tangle diagram is recorded by a tangle in generic position that
projects to it, and one diagram is put on top of another by `TangleB.IsProduct`.

## Main definitions

* `TangleB.QDiagram a c`: the q-tangle diagrams with `a` interval components and `c` closed
  components.
* `TangleB.QDiagram.IsProduct D₁ D₂ D`: the q-tangle diagram `D` is the product `D₁ × D₂`.
-/

namespace TangleB

/-- The tangle `T` with the non-associative words `u` and `v` in the symbols `+` (`true`) and
`-` (`false`) is a q-tangle diagram: `T` is in generic position, so that it has a plane diagram;
erasing the parentheses of `u` gives the word of signs of `T` on its top boundary line, and
erasing those of `v` gives its word of signs on the bottom boundary line. -/
def IsQDiagram {a c : ℕ} (T : TangleB a c) (u v : NonAssocWord Bool) : Prop :=
  T.HasGenericProjection ∧ FreeMonoid.toList (NonAssocWord.toFreeMonoid u) = T.topWord ∧
    FreeMonoid.toList (NonAssocWord.toFreeMonoid v) = T.botWord

/-- The q-tangle diagrams with `a` interval components and `c` closed components: the triples of
a tangle in generic position, which records the tangle diagram, a non-associative word for the
top boundary line and one for the bottom boundary line, subject to `TangleB.IsQDiagram`. -/
def QDiagram (a c : ℕ) : Type :=
  {D : TangleB a c × NonAssocWord Bool × NonAssocWord Bool // IsQDiagram D.1 D.2.1 D.2.2}

namespace QDiagram

variable {a c a₁ c₁ a₂ c₂ : ℕ}

/-- The tangle in generic position that records the tangle diagram of a q-tangle diagram. -/
def tangle (D : QDiagram a c) : TangleB a c :=
  D.1.1

/-- The non-associative word `w_t` of a q-tangle diagram, on its top boundary line. -/
def topParen (D : QDiagram a c) : NonAssocWord Bool :=
  D.1.2.1

/-- The non-associative word `w_b` of a q-tangle diagram, on its bottom boundary line. -/
def botParen (D : QDiagram a c) : NonAssocWord Bool :=
  D.1.2.2

/-- `IsProduct D₁ D₂ D`: the q-tangle diagram `D` is the product `D₁ × D₂` of the q-tangle
diagrams `D₁` and `D₂`.  The word of `D₁` on its bottom line is the word of `D₂` on its top line,
with the same parentheses; the tangle diagram of `D` is that of `D₁` put on top of that of `D₂`,
the end points of `D₁` on its bottom line being joined to the end points of `D₂` on its top line;
and `D` carries the word of `D₁` on the top line and the word of `D₂` on the bottom line.

See more: le-murakami-universal-vk p.6
Convention: a relation between three q-tangle diagrams, as `TangleB.IsProduct` is, not an operation: joining arcs needs representatives that fit together smoothly, and two products differ by a reparametrisation; a tangle diagram is recorded by a tangle in generic position that projects to it. -/
def IsProduct (D₁ : QDiagram a₁ c₁) (D₂ : QDiagram a₂ c₂) (D : QDiagram a c) : Prop :=
  D₁.botParen = D₂.topParen ∧ TangleB.IsProduct D₁.tangle D₂.tangle D.tangle ∧
    D.topParen = D₁.topParen ∧ D.botParen = D₂.botParen

end QDiagram

end TangleB
