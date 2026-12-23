/-
The algebra of chord diagrams on `n` strands.
-/
import Canon.StrandChord.Algebra

/-!
# The algebra `P_n` of chord diagrams on `n` strands

For a natural number `n` the chord diagrams on `n` numbered vertical strands span, modulo the
four-term relations, a graded algebra: two diagrams are multiplied by stacking the first above the
second, and the degree of a diagram is its number of chords.  The algebra `P_n` is its
completion: a formal sum of terms of all degrees is an element, and the product is extended to
these sums.

* `StrandChord.StringChordAlgebra R n`: the algebra `P_n` over `R`.
-/

namespace StrandChord

/-- The algebra `P_n` of chord diagrams on `n` strands over `R`: the degree-completed space of
chord diagrams on `n` numbered vertical strands, with the product in which `D₁ · D₂` is the
diagram `D₁` stacked above `D₂`, extended bilinearly and to the completion.

It is the graded completion, with respect to the number of chords, of the algebra
`StrandChord.ChordAlgebra R (Fin n)` of chord diagrams on the strands `0, …, n - 1` modulo the
four-term relations: its elements are the formal sums `x₀ + x₁ + x₂ + ⋯` in which `x_d` is a
combination of diagrams with `d` chords, kept as the power series `∑ x_d T ^ d`, and two of them
are multiplied by collecting the products of terms of equal total degree.

See more: le-murakami-ohtsuki p.7
See more: le-murakami-universal-vk p.4
Convention: the coefficients are any commutative ring, a field in the source; strands are numbered from `0`; chord diagrams are taken modulo the four-term relations alone; the direction of the strands, downwards in the source, plays no role in them; the first factor of a product is the upper diagram. -/
noncomputable def StringChordAlgebra (R : Type*) [CommRing R] (n : ℕ) :
    Subalgebra R (PowerSeries (ChordAlgebra R (Fin n))) :=
  GradedCompletion (ChordAlgebra.degreePart R (Fin n))

end StrandChord
