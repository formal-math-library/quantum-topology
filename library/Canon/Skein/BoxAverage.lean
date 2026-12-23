import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Finsupp.SMul
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Sym.Sym2
import Mathlib.GroupTheory.Perm.Basic

/-!
# The box that averages over the ways of joining strands

In the graphical calculus of diagrams made of strands (D. Thurston, *Positive basis for
surface skein algebras*, Section 4) a box with the number `n` inside, met by `n` strands on
each of two opposite sides, stands for the average of the `n!` diagrams in which the box is
erased and the strands of the two sides are joined in one of the possible ways.

A diagram made of strands is recorded by the segments of its strands between the points
through which it is drawn. A diagram with a box is given by its strands outside the box and
the points where they meet the two sides of the box; erasing the box and joining the strands
adds `n` segments across the box.

## Main definitions

* `BoxNotation.IsStrandDiagram`: a collection of segments that is a diagram made of strands.
* `BoxNotation.Boxed`: the diagrams made of strands with a box labelled `n`.
* `BoxNotation.Boxed.join`: the diagram `D_σ` in which the box is erased and the strand `i` of
  the first side is joined to the strand `σ i` of the second side.
* `BoxNotation.Boxed.average`: the combination `(1 / n!) ∑ σ, D_σ` that the diagram with the
  box stands for.
-/

namespace BoxNotation

variable {P : Type*} [DecidableEq P]

/-- The number of the segments of a collection that end at the point `p`. -/
def ends (S : Multiset (Sym2 P)) (p : P) : ℕ :=
  S.countP (p ∈ ·)

/-- A collection of segments, each joining two of the points `P`, is a diagram made of
strands: every segment joins two different points and at most two segments end at any point,
so that the segments form chains, the strands, which end at the points where one segment
ends, or close up. -/
def IsStrandDiagram (S : Multiset (Sym2 P)) : Prop :=
  (∀ s ∈ S, ¬ s.IsDiag) ∧ ∀ p, ends S p ≤ 2

/-- The segments `outside` and the points `first i` and `second i`, for `i` among the `n`
numbers of the strands on a side, are those of a diagram made of strands with a box labelled
`n`, met by `n` strands on each of two opposite sides: outside the box the diagram is made of
strands, the points where the strands meet the first side and those where they meet the second
side are `2n` different points, and exactly one segment ends at each of them, the end of the
strand that meets the box there. -/
def IsBoxed {n : ℕ} (outside : Multiset (Sym2 P)) (first second : Fin n ↪ P) : Prop :=
  IsStrandDiagram outside ∧ (∀ i j, first i ≠ second j) ∧
    (∀ i, ends outside (first i) = 1) ∧ ∀ i, ends outside (second i) = 1

variable (P)

/-- The diagrams made of strands in which a **box labelled `n`** is drawn, with `n` strands
meeting one side of the box and `n` strands meeting the opposite side. Such a diagram is
given by the segments of its strands outside the box and by the points where the strands
meet the first side and the second side of the box. -/
def Boxed (n : ℕ) : Type _ :=
  {D : Multiset (Sym2 P) × (Fin n ↪ P) × (Fin n ↪ P) // IsBoxed D.1 D.2.1 D.2.2}

variable {P}

namespace Boxed

variable {n : ℕ}

/-- The segments of the strands of a diagram with a box that lie outside the box. -/
def outside (D : Boxed P n) : Multiset (Sym2 P) :=
  D.1.1

/-- The points where the strands meet the first side of the box. -/
def first (D : Boxed P n) : Fin n ↪ P :=
  D.1.2.1

/-- The points where the strands meet the second side of the box. -/
def second (D : Boxed P n) : Fin n ↪ P :=
  D.1.2.2

/-- The diagram `D_σ` obtained from a diagram with a box labelled `n` by erasing the box and
joining, for every `i`, the strand `i` of the first side to the strand `σ i` of the second
side: the segments outside the box together with a segment from `first i` to `second (σ i)`
for every `i`. -/
def join (D : Boxed P n) (σ : Equiv.Perm (Fin n)) : Multiset (Sym2 P) :=
  D.outside + Finset.univ.val.map fun i => s(D.first i, D.second (σ i))

/-- The linear combination of diagrams that a diagram with a **box labelled `n`** stands
for: the average `(1 / n!) ∑ σ, D_σ`, over all the permutations `σ` of the `n` strands, of
the diagrams `D_σ` in which the box is erased and the strand `i` of the first side is joined
to the strand `σ i` of the second side. The box averages over all the ways of joining the
strands of its two sides.

See more: thurston-positive-basis-skein p.5
See more: thurston-positive-basis-skein p.1
Convention: a diagram made of strands is recorded by the segments of its strands between the points through which it is drawn, as a multiset of unordered pairs of points, so that a diagram is a picture and not a class of pictures; the strands on each side of the box are numbered `0, …, n - 1`; the linear combinations of diagrams are the formal combinations with rational coefficients. -/
noncomputable def average (D : Boxed P n) : Multiset (Sym2 P) →₀ ℚ :=
  ((n.factorial : ℚ)⁻¹) • ∑ σ : Equiv.Perm (Fin n), Finsupp.single (D.join σ) 1

end Boxed

end BoxNotation
