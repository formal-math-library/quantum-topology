/-
The completed algebra of chord diagrams on three lines.
-/
import Canon.StrandChord.Algebra

/-!
# The algebra `Â(3)` of formal sums of chord diagrams on three lines

The chord diagrams on three numbered oriented lines span, modulo the four-term relations, the
graded algebra `A(3) = A(3, 0)`, whose product glues the lines of two diagrams end to end.  Its
graded completion `Â(3)` consists of the formal infinite sums with one term in each degree, and
the product is extended to these sums degree by degree.  Drinfeld associators are elements of
`Â(3)`.

The library has the completed algebra for strands indexed by any type,
`StrandChord.CompletedChordAlgebra`; the three lines are the strands `0, 1, 2`.

## Main definitions

* `StrandChord.CompletedLinesThree R`: the algebra `Â(3)` over `R`.
-/

namespace StrandChord

/-- The algebra **`Â(3) = Â(3, 0)`** of chord diagrams on three numbered oriented lines and no
circle, completed, over `R`.  Its elements are the formal infinite sums `a₀ + a₁ + a₂ + ⋯` in
which `a_n` lies in `A_n(3, 0)`, the module spanned by the classes of the chord diagrams with
`n` chords on the three lines, subject to the four-term relations only: a diagram with an
isolated chord is not set to zero.  The sums are added and multiplied degree by degree, the
product of the classes of two diagrams being the class of the diagram on the lines glued end to
end, the `i`-th line of the first continued by the `i`-th line of the second, with all the chords
of both.

The lines are the strands `0, 1, 2` of the completed algebra
`StrandChord.CompletedChordAlgebra` of chord diagrams on strands: the term of degree `n` of an
element `x` is `GradedCompletion.component _ n x`, an element of
`StrandChord.ChordAlgebra.degreePart R (Fin 3) n`, and the class of a diagram `D` is
`StrandChord.CompletedChordAlgebra.ofDiagram R D`.

See more: chmutov-duzhin-kontsevich-integral p.2
See more: chmutov-duzhin-kontsevich-integral p.2
Convention: the coefficients are any commutative ring, a field in the source; the lines are numbered from `0`; a line is a vertical strand taken with the orientation from its top to its bottom, as the strings of Le and Murakami are, and the points of a diagram on it are counted from its end; in a product the first factor is on top, so that each line of the first factor is continued, in the direction of its orientation, by the line of the second factor. -/
abbrev CompletedLinesThree (R : Type*) [CommRing R] : Type _ :=
  CompletedChordAlgebra R (Fin 3)

end StrandChord
