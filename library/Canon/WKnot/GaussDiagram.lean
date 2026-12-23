import Canon.WKnot.ArrowDiagram
import Mathlib.Data.Finset.Basic

/-!
# Long Gauss diagrams and long w-knots

A long w-knot diagram is recorded by its Gauss diagram (Bar-Natan and Dancso, *Finite type
invariants of w-knotted objects I*, Remark 3.4): an arrow diagram on a long line in which
every arrow carries the sign of a crossing and points from the over strand to the under
strand. Long w-knots (Definition 3.1) are the classes of Gauss diagrams under the moves
R1ˢ, R2, R3 and OC.
-/

namespace WKnot

variable {ι : Type*}

/-- A word whose arrows are pairs (number, sign) is a Gauss word when the numbers of its
tails, read from left to right, are `0, 1, …, n - 1` and its heads are a rearrangement of
its tails: every arrow has exactly one tail and one head, both with the same sign. -/
def IsGaussWord (w : List ((ℕ × ℤˣ) ⊕ (ℕ × ℤˣ))) : Prop :=
  (tails w).map Prod.fst = List.range (tails w).length ∧ (heads w).Perm (tails w)

instance (w : List ((ℕ × ℤˣ) ⊕ (ℕ × ℤˣ))) : Decidable (IsGaussWord w) := by
  unfold IsGaussWord
  infer_instance

/-- A **Gauss diagram** on a long line, that is a long v-knot (or w-knot) diagram: a skeleton
line with signed arrows marked along it, one arrow for each real crossing, pointing from the
over strand to the under strand and carrying the sign of the crossing. Virtual crossings
leave no trace. It is given by the word read along the skeleton, `Sum.inl (i, s)` for the
tail (the over passage) and `Sum.inr (i, s)` for the head (the under passage) of the
crossing `i` of sign `s`, the crossings being numbered in the order of their tails.

See more: bar-natan-dancso-w-knotted-i p.23
See more: bar-natan-dancso-w-knotted-i p.22
Convention: a diagram is recorded by its Gauss diagram, so planar diagrams that differ by planar isotopy, virtual Reidemeister moves and mixed moves are equal; signs are units of ℤ, `1` for a positive crossing. -/
structure LongGaussDiagram where
  /-- The passages through the real crossings, in their order along the skeleton. -/
  word : List ((ℕ × ℤˣ) ⊕ (ℕ × ℤˣ))
  /-- Every crossing has one over and one under passage, numbered in order of the tails. -/
  isGaussWord : IsGaussWord word
deriving DecidableEq

namespace LongGaussDiagram

/-- The Gauss diagram of a signed word over any type of arrow names, obtained by numbering
the arrows in the order of their tails. A word in which some arrow does not have exactly one
tail and one head is sent to the empty diagram. -/
def ofWord [DecidableEq ι] (w : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))) : LongGaussDiagram :=
  if h : IsGaussWord (renumberSigned w) then ⟨renumberSigned w, h⟩ else ⟨[], by decide⟩

/-- The number of real crossings of a diagram. -/
def crossings (G : LongGaussDiagram) : ℕ :=
  (tails G.word).length

/-- The sign of the crossing numbered `i`, as an integer; `0` if there is no such crossing. -/
def sign (G : LongGaussDiagram) (i : ℕ) : ℤ :=
  ((tails G.word).lookup i).elim 0 (fun s => (s : ℤ))

/-- The diagram left when the crossings numbered in `K` are made virtual, that is when
their arrows are removed. -/
def erase (G : LongGaussDiagram) (K : Finset ℕ) : LongGaussDiagram :=
  ofWord (G.word.filter (fun x => (arrowOf x).1 ∉ K))

end LongGaussDiagram

/-- Overcrossings commute: two consecutive over passages may be exchanged. -/
def OCMove (G G' : LongGaussDiagram) : Prop :=
  ∃ a ∈ tails G.word, ∃ b ∈ tails G.word, [Sum.inl a, Sum.inl b] <:+: G.word ∧
    G' = LongGaussDiagram.ofWord (swapLetters (Sum.inl a) (Sum.inl b) G.word)

instance (G G' : LongGaussDiagram) : Decidable (OCMove G G') := by
  unfold OCMove
  infer_instance

/-- The spun first Reidemeister move: a kink, that is a crossing whose two passages are
consecutive, may be turned over, keeping its sign. -/
def R1sMove (G G' : LongGaussDiagram) : Prop :=
  ∃ a ∈ tails G.word, Adjacent G.word (Sum.inl a) (Sum.inr a) ∧
    G' = LongGaussDiagram.ofWord (swapLetters (Sum.inl a) (Sum.inr a) G.word)

instance (G G' : LongGaussDiagram) : Decidable (R1sMove G G') := by
  unfold R1sMove
  infer_instance

/-- The second Reidemeister move: two crossings of opposite signs whose over passages are
consecutive and whose under passages are consecutive may be removed. -/
def R2Move (G G' : LongGaussDiagram) : Prop :=
  ∃ a ∈ tails G.word, ∃ b ∈ tails G.word, b.2 = -a.2 ∧
    Adjacent G.word (Sum.inl a) (Sum.inl b) ∧ Adjacent G.word (Sum.inr a) (Sum.inr b) ∧
      G' = LongGaussDiagram.ofWord (deleteArrow b (deleteArrow a G.word))

instance (G G' : LongGaussDiagram) : Decidable (R2Move G G') := by
  unfold R2Move
  infer_instance

/-- The third Reidemeister move. Three strands cross pairwise: `a` is the crossing of the
top strand over the middle one, `b` of the top over the bottom, `c` of the middle over the
bottom, and on each strand its two passages are consecutive. The move reverses the order of
the two passages on each strand. The signs are those of three strands in the plane:
`sign a * sign b` is `1` exactly when the middle and the bottom strand both meet `a`, `b`
before `c` or both after, and `sign b * sign c` is `1` exactly when the top and the middle
strand both meet `a` before their other crossing or both after. -/
def R3Move (G G' : LongGaussDiagram) : Prop :=
  ∃ a ∈ tails G.word, ∃ b ∈ tails G.word, ∃ c ∈ tails G.word, a ≠ c ∧
    Adjacent G.word (Sum.inl a) (Sum.inl b) ∧ Adjacent G.word (Sum.inr a) (Sum.inl c) ∧
    Adjacent G.word (Sum.inr b) (Sum.inr c) ∧
    a.2 * b.2 = orderSign G.word (Sum.inr a) (Sum.inl c) * orderSign G.word (Sum.inr b) (Sum.inr c) ∧
    b.2 * c.2 = orderSign G.word (Sum.inl a) (Sum.inl b) * orderSign G.word (Sum.inr a) (Sum.inl c) ∧
      G' = LongGaussDiagram.ofWord (triangleSwap a b c G.word)

instance (G G' : LongGaussDiagram) : Decidable (R3Move G G') := by
  unfold R3Move
  infer_instance

/-- One of the moves that generate the equivalence of long w-knot diagrams. -/
def WMove (G G' : LongGaussDiagram) : Prop :=
  R1sMove G G' ∨ R2Move G G' ∨ R3Move G G' ∨ OCMove G G'

instance (G G' : LongGaussDiagram) : Decidable (WMove G G') := by
  unfold WMove
  infer_instance

/-- A **long w-knot**: a class of long w-knot diagrams (Gauss diagrams) under the
equivalence generated by the spun first Reidemeister move, the second and third
Reidemeister moves and the relation that overcrossings commute. The first Reidemeister move
and the relation that undercrossings commute are not imposed.

See more: bar-natan-dancso-w-knotted-i p.22
See more: bar-natan-dancso-w-knotted-i p.23
Convention: on Gauss diagrams the virtual moves VR1, VR2, VR3 and the mixed move M change nothing, so only R1ˢ, R2, R3 and OC remain; each is imposed for every orientation of the strands. -/
def LongWKnot : Type :=
  Quot WMove

/-- The long w-knot of a diagram. -/
def LongWKnot.mk (G : LongGaussDiagram) : LongWKnot :=
  Quot.mk WMove G

end WKnot
