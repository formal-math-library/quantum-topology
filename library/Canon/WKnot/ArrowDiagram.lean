import Canon.WKnot.Word

/-!
# Arrow diagrams on a long line

Arrow diagrams in the sense of Bar-Natan and Dancso, *Finite type invariants of w-knotted
objects I*, Definition 3.8: chord diagrams on a long skeleton line whose chords are oriented.

A diagram is recorded by the word that one reads along the skeleton: each arrow contributes
two letters, its tail `Sum.inl a` and its head `Sum.inr a`. Words over an arbitrary type of
arrow names are used for constructions; the diagram itself is the word whose arrows are
numbered by the order of their tails (`ArrowDiagram.ofWord`).
-/

namespace WKnot

variable {ι : Type*}

/-- A word over `ℕ ⊕ ℕ` is an arrow word when its tails, read from left to right, are
numbered `0, 1, …, n - 1` and its heads are a rearrangement of its tails: every arrow has
exactly one tail and one head, and the arrows are numbered in the order of their tails. -/
def IsArrowWord (w : List (ℕ ⊕ ℕ)) : Prop :=
  tails w = List.range (tails w).length ∧ (heads w).Perm (tails w)

instance (w : List (ℕ ⊕ ℕ)) : Decidable (IsArrowWord w) := by
  unfold IsArrowWord
  infer_instance

/-- An **arrow diagram** on a long line: finitely many arrows (oriented chords), each with
its tail and its head at two of the `2n` marked points of an oriented skeleton line. It is
given by the word read along the skeleton, `Sum.inl i` for the tail and `Sum.inr i` for the
head of the arrow `i`, the arrows being numbered `0, …, n - 1` in the order of their tails.

See more: bar-natan-dancso-w-knotted-i p.25
Convention: the diagram is recorded as the word of its arrow ends along the skeleton, arrows numbered by the order of their tails; this numbering is forced, so equal diagrams have equal words. -/
structure ArrowDiagram where
  /-- The ends of the arrows, in their order along the skeleton. -/
  word : List (ℕ ⊕ ℕ)
  /-- Every arrow has one tail and one head, and the tails are numbered in order. -/
  isArrowWord : IsArrowWord word
deriving DecidableEq

namespace ArrowDiagram

/-- The degree of an arrow diagram is the number of its arrows. -/
def degree (D : ArrowDiagram) : ℕ :=
  (tails D.word).length

/-- The arrow diagram of a word over any type of arrow names, obtained by numbering the
arrows in the order of their tails. A word in which some arrow does not have exactly one
tail and one head is sent to the empty diagram. -/
def ofWord [DecidableEq ι] (w : List (ι ⊕ ι)) : ArrowDiagram :=
  if h : IsArrowWord (renumber w) then ⟨renumber w, h⟩ else ⟨[], by decide⟩

end ArrowDiagram

end WKnot
