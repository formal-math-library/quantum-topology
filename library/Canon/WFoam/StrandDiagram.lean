import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Range
import Mathlib.Data.Fintype.Pi

/-!
# Arrow diagrams on vertical strands

An arrow diagram on `n` vertical strands, in the sense of Bar-Natan and Dancso, *Finite type
invariants of w-knotted objects II*, Section 3.1: finitely many arrows (oriented chords), each
with its tail and its head on one of `n` upward strands.

A diagram is recorded by the words read upwards along the strands: the arrow `a` contributes
the letter `Sum.inl a` at its tail and the letter `Sum.inr a` at its head, and the arrows are
numbered `0, …, d - 1`. The numberings of one picture are different elements here; they are
identified in the algebra `WFoamB.ArrowAlgebra`.

## Main definitions

* `WFoamB.StrandDiagram n`: arrow diagrams on `n` strands, with numbered arrows.
* `WFoamB.StrandDiagram.stack`: one diagram placed on top of another.
* `WFoamB.StrandDiagram.reattach`: an arrow end moved next to another end.
* `WFoamB.StrandDiagram.arrow i j`: the diagram with one arrow, from strand `i` to strand `j`.
-/

namespace WFoamB

variable {n : ℕ}

namespace ArrowWord

/-- All the letters of a family of words, strand after strand. -/
def ends (w : Fin n → List (ℕ ⊕ ℕ)) : List (ℕ ⊕ ℕ) :=
  (List.finRange n).flatMap w

/-- The number of arrows of a family of words in which every arrow has two ends: half the
number of letters. -/
def degree (w : Fin n → List (ℕ ⊕ ℕ)) : ℕ :=
  (ends w).length / 2

/-- A family of words is the family of an arrow diagram when its letters are, each exactly
once, the tails `Sum.inl a` and the heads `Sum.inr a` of the arrows `a = 0, …, d - 1`. -/
def IsValid (w : Fin n → List (ℕ ⊕ ℕ)) : Prop :=
  (ends w).Perm ((List.range (degree w)).flatMap fun a => [Sum.inl a, Sum.inr a])

instance (w : Fin n → List (ℕ ⊕ ℕ)) : Decidable (IsValid w) := by
  unfold IsValid
  infer_instance

/-- Rename the arrows of a family of words along `σ`. -/
def rename (σ : ℕ → ℕ) (w : Fin n → List (ℕ ⊕ ℕ)) : Fin n → List (ℕ ⊕ ℕ) :=
  fun i => (w i).map (Sum.map σ σ)

end ArrowWord

/-- An arrow diagram on `n` vertical strands with numbered arrows: finitely many arrows, each
with a tail and a head at marked points of `n` strands that run upwards. The arrows are
numbered `0, …, d - 1`, and the diagram is given by the word of arrow ends met along each
strand from the bottom to the top, `Sum.inl a` for the tail and `Sum.inr a` for the head of
the arrow `a`; each of these `2 d` letters occurs exactly once. The numberings of one picture
are identified in `WFoamB.ArrowAlgebra`. -/
def StrandDiagram (n : ℕ) : Type :=
  {w : Fin n → List (ℕ ⊕ ℕ) // ArrowWord.IsValid w}

instance (n : ℕ) : DecidableEq (StrandDiagram n) :=
  inferInstanceAs (DecidableEq {w : Fin n → List (ℕ ⊕ ℕ) // ArrowWord.IsValid w})

namespace StrandDiagram

/-- The degree of an arrow diagram: the number of its arrows. -/
def degree (D : StrandDiagram n) : ℕ :=
  ArrowWord.degree D.1

/-- The diagram without arrows. -/
def empty (n : ℕ) : StrandDiagram n :=
  ⟨fun _ => [], by simp [ArrowWord.IsValid, ArrowWord.ends, ArrowWord.degree]⟩

/-- The diagram with the given words on its strands. A family of words that is not the family
of a diagram is sent to the diagram without arrows. -/
def ofWord (w : Fin n → List (ℕ ⊕ ℕ)) : StrandDiagram n :=
  if h : ArrowWord.IsValid w then ⟨w, h⟩ else empty n

/-- Stacking: the diagram `E` placed on top of the diagram `D`. On every strand the word of
`D` is followed by the word of `E`, whose arrows are renumbered after those of `D`. -/
def stack (D E : StrandDiagram n) : StrandDiagram n :=
  ofWord fun i => D.1 i ++ (E.1 i).map (Sum.map (· + D.degree) (· + D.degree))

/-- Move the arrow end `m` next to the arrow end `m'`: immediately below `m'` on its strand
when `below` is true, immediately above it otherwise. All other ends keep their places. -/
def reattach (D : StrandDiagram n) (m m' : ℕ ⊕ ℕ) (below : Bool) : StrandDiagram n :=
  ofWord fun i => (D.1 i).flatMap fun e =>
    if e = m then [] else if e = m' then (if below then [m, m'] else [m', m]) else [e]

/-- The diagram with a single arrow, from strand `i` to strand `j`. For `i = j` the head is
placed above the tail. -/
def arrow (i j : Fin n) : StrandDiagram n :=
  ofWord fun k => (if k = i then [Sum.inl 0] else []) ++ (if k = j then [Sum.inr 0] else [])

end StrandDiagram

end WFoamB
