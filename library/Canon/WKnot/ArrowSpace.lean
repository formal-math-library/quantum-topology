import Canon.WKnot.ArrowDiagram
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.Field.Rat

/-!
# The space of arrow diagrams on a long line

The graded space `𝒜ˢʷ(↑)` of Bar-Natan and Dancso, *Finite type invariants of w-knotted
objects I*, Section 3.2: formal rational combinations of arrow diagrams on a long line modulo
the 6T, TC (tails commute) and RI (rotation number independence) relations, graded by the
number of arrows, and its graded completion.
-/

namespace WKnot

open ArrowDiagram

/-- Two arrow diagrams that differ by a TC (tails commute) relation: the second arises from
the first by exchanging two consecutive tails. -/
def TCPair (D D' : ArrowDiagram) : Prop :=
  ∃ a ∈ tails D.word, ∃ b ∈ tails D.word, [Sum.inl a, Sum.inl b] <:+: D.word ∧
    D' = ArrowDiagram.ofWord (swapLetters (Sum.inl a) (Sum.inl b) D.word)

instance (D D' : ArrowDiagram) : Decidable (TCPair D D') := by
  unfold TCPair
  infer_instance

/-- Two arrow diagrams that differ by an RI relation: the first has an isolated arrow, its
tail immediately followed by its head, and the second arises by reversing that arrow. -/
def RIPair (D D' : ArrowDiagram) : Prop :=
  ∃ a ∈ tails D.word, [Sum.inl a, Sum.inr a] <:+: D.word ∧
    D' = ArrowDiagram.ofWord (swapLetters (Sum.inl a) (Sum.inr a) D.word)

instance (D D' : ArrowDiagram) : Decidable (RIPair D D') := by
  unfold RIPair
  infer_instance

/-- Three arrows `a`, `b`, `c` of a word form a triangle: the tails of `a` and `b` are
consecutive, the head of `a` is immediately followed by the tail of `c`, and the heads of
`b` and `c` are consecutive. Reading the three pairs as three strands placed along the
skeleton, `a` runs from the first strand to the second, `b` from the first to the third and
`c` from the second to the third, and on each strand `a` comes before `b` before `c`. -/
def IsTriangle (w : List (ℕ ⊕ ℕ)) (a b c : ℕ) : Prop :=
  a ≠ c ∧ [Sum.inl a, Sum.inl b] <:+: w ∧ [Sum.inr a, Sum.inl c] <:+: w ∧
    [Sum.inr b, Sum.inr c] <:+: w

instance (w : List (ℕ ⊕ ℕ)) (a b c : ℕ) : Decidable (IsTriangle w a b c) := by
  unfold IsTriangle
  infer_instance

/-- The six diagrams of the 6T relation attached to a triangle `a`, `b`, `c`, with their
signs. The three with sign `1` arise from the word by removing one of `c`, `b`, `a`: they are
the three products of two of the arrows in the order `a`, `b`, `c`. The three with sign `-1`
arise in the same way after the order within each of the three pairs has been reversed: they
are the same products taken in the opposite order. -/
def sixTerms (w : List (ℕ ⊕ ℕ)) (a b c : ℕ) : List (ℤ × ArrowDiagram) :=
  [(1, ArrowDiagram.ofWord (deleteArrow c w)),
    (1, ArrowDiagram.ofWord (deleteArrow b w)),
    (1, ArrowDiagram.ofWord (deleteArrow a w)),
    (-1, ArrowDiagram.ofWord (deleteArrow c (triangleSwap a b c w))),
    (-1, ArrowDiagram.ofWord (deleteArrow b (triangleSwap a b c w))),
    (-1, ArrowDiagram.ofWord (deleteArrow a (triangleSwap a b c w)))]

/-- The TC, RI and 6T relations among formal combinations of arrow diagrams. -/
def arrowRelations : Set (ArrowDiagram →₀ ℚ) :=
  {r | ∃ D D' : ArrowDiagram, (TCPair D D' ∨ RIPair D D') ∧
      r = Finsupp.single D 1 - Finsupp.single D' 1} ∪
    {r | ∃ (D : ArrowDiagram) (a b c : ℕ), IsTriangle D.word a b c ∧
      r = ((sixTerms D.word a b c).map fun p => Finsupp.single p.2 (p.1 : ℚ)).sum}

noncomputable section

/-- The space `𝒜ˢʷ(↑)` of **arrow diagrams on a long line**: formal rational combinations
of arrow diagrams modulo the 6T relations (for three strands placed along the skeleton in
any order, with any further arrows), the TC relations (two consecutive tails commute) and
the RI relations (an isolated arrow may be reversed).

See more: bar-natan-dancso-w-knotted-i p.26
Convention: of the four spaces of the source this is 𝒜ˢʷ(↑), the quotient of 𝒜ʷ(↑) by RI, with rational coefficients; the strands of a 6T relation are placed along the skeleton with its orientation. -/
def ArrowSpace : Type :=
  (ArrowDiagram →₀ ℚ) ⧸ Submodule.span ℚ arrowRelations
deriving AddCommGroup, Module ℚ

end

namespace ArrowSpace

/-- The class of an arrow diagram in the space of arrow diagrams. -/
noncomputable def of (D : ArrowDiagram) : ArrowSpace :=
  Submodule.Quotient.mk (Finsupp.single D 1)

/-- The part of degree `m` of the space of arrow diagrams: the span of the classes of the
diagrams with exactly `m` arrows.

See more: bar-natan-dancso-w-knotted-i p.26 -/
noncomputable def degreePart (m : ℕ) : Submodule ℚ ArrowSpace :=
  Submodule.span ℚ {x | ∃ D : ArrowDiagram, D.degree = m ∧ x = of D}

noncomputable section

/-- The graded completion of the space of arrow diagrams: formal infinite sums with one
term in each degree. It is a rational vector space: sums and scalar multiples are taken
degree by degree.

See more: bar-natan-dancso-w-knotted-i p.13
See more: bar-natan-dancso-w-knotted-i p.26 -/
def Completion : Type :=
  (m : ℕ) → degreePart m
deriving AddCommGroup, Module ℚ

end

end ArrowSpace

end WKnot
