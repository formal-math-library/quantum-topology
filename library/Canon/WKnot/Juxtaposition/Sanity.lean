import Canon.Lemmas.WKnot.Juxtaposition

/-!
# Tests for the juxtaposition of arrow diagrams

Values of the juxtaposition on small diagrams, its word in general, and its laws: it is
associative with the empty diagram as unit, it adds the numbers of arrows, and it is not
commutative on diagrams.
-/

namespace WKnot.Juxtaposition.Sanity

open ArrowDiagram

/-- The diagram without arrows. -/
def empty : ArrowDiagram := ⟨[], by decide⟩

/-- The diagram with one arrow whose tail comes before its head. -/
def arrowRight : ArrowDiagram := ⟨[Sum.inl 0, Sum.inr 0], by decide⟩

/-- The diagram with one arrow whose head comes before its tail. -/
def arrowLeft : ArrowDiagram := ⟨[Sum.inr 0, Sum.inl 0], by decide⟩

/-- Two nested arrows: the two tails, then the two heads in the opposite order. -/
def nested : ArrowDiagram := ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0], by decide⟩

/-- An arrow pointing right followed by an arrow pointing left. -/
theorem juxtapose_arrowRight_arrowLeft :
    (⟨[Sum.inl 0, Sum.inr 0], by decide⟩ : ArrowDiagram).juxtapose
        ⟨[Sum.inr 0, Sum.inl 0], by decide⟩ =
      ⟨[Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inl 1], by decide⟩ := by
  decide

/-- The arrows of the first diagram come first on the skeleton and keep their numbers; those
of the second diagram are numbered after them. -/
theorem juxtapose_nested_arrowLeft :
    nested.juxtapose arrowLeft =
      ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0, Sum.inr 2, Sum.inl 2], by decide⟩ := by
  decide

/-- Juxtaposition is not commutative on diagrams. -/
theorem juxtapose_arrowRight_arrowLeft_ne :
    arrowRight.juxtapose arrowLeft ≠ arrowLeft.juxtapose arrowRight := by
  decide

/-- The word of a juxtaposition is the word of the first diagram followed by the word of the
second, whose arrows are renumbered after those of the first. -/
theorem word_juxtapose (D E : ArrowDiagram) :
    (D.juxtapose E).word = D.word ++ E.word.map (Sum.map (D.degree + ·) (D.degree + ·)) :=
  WKnot.word_juxtapose D E

/-- The number of arrows of a juxtaposition is the sum of the numbers of arrows. -/
theorem degree_juxtapose (D E : ArrowDiagram) :
    (D.juxtapose E).degree = D.degree + E.degree :=
  WKnot.degree_juxtapose D E

/-- Juxtaposition is associative. -/
theorem juxtapose_assoc (D E G : ArrowDiagram) :
    (D.juxtapose E).juxtapose G = D.juxtapose (E.juxtapose G) :=
  WKnot.juxtapose_assoc D E G

/-- The empty diagram is a left unit. -/
theorem empty_juxtapose (D : ArrowDiagram) : empty.juxtapose D = D :=
  WKnot.nil_juxtapose D _

/-- The empty diagram is a right unit. -/
theorem juxtapose_empty (D : ArrowDiagram) : D.juxtapose empty = D :=
  WKnot.juxtapose_nil D _

/-- The juxtaposition of the diagrams of two words is the diagram of their concatenation,
the arrows of the two words being kept apart: the names of the arrows do not matter. -/
theorem juxtapose_ofWord :
    (ofWord [Sum.inl (7 : ℤ), Sum.inr 7]).juxtapose (ofWord [Sum.inr true, Sum.inl true]) =
      ofWord [Sum.inl 5, Sum.inr 5, Sum.inr 3, Sum.inl 3] := by
  decide

end WKnot.Juxtaposition.Sanity
