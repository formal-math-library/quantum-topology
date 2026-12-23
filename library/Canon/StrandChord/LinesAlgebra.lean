/-
The algebra of chord diagrams on `p` lines.
-/
import Canon.StrandChord.Algebra

/-!
# The algebra `A(p)` of chord diagrams on `p` lines

A chord diagram on `p` numbered oriented lines is a finite set of chords, each joining two
points of the lines, all end points different, up to the diffeomorphisms that keep every line
and its orientation.  The diagrams of all orders span, modulo the four-term relations, a graded
module, and gluing the lines of two diagrams end to end, each line to the line of the same
number, makes it an algebra: the algebra `A(p)`.

The library has this algebra for strands indexed by any type, `StrandChord.ChordAlgebra`; the
lines are the strands `0, …, p - 1`.

## Main definitions

* `StrandChord.LinesAlgebra R p`: the algebra `A(p)` over `R`.
* `StrandChord.LinesAlgebra.cls R D`: the class in `A(p)` of a chord diagram `D` on the `p`
  lines.
-/

namespace StrandChord

/-- The algebra **`A(p)`** of chord diagrams on `p` numbered oriented lines, over `R`.  It is
spanned by the classes of the chord diagrams of all orders on the `p` lines, subject to the
four-term relations, and the product of the classes of two diagrams is the class of the diagram
on the lines glued end to end, the `i`-th line to the `i`-th line, with all the chords of both.
The classes of the diagrams with `n` chords span its part of degree `n`, the space `A_n(p, 0)`,
and the algebra is the direct sum of these parts.

The lines are the strands `0, …, p - 1` of the algebra `StrandChord.ChordAlgebra` of chord
diagrams on strands: a diagram is a `StrandChord.Diagram (Fin p)`, its class is
`StrandChord.ChordAlgebra.of R (Fin p) D`, and the part of degree `n` is
`StrandChord.ChordAlgebra.degreePart R (Fin p) n`.

See more: chmutov-duzhin-kontsevich-integral p.2
See more: le-murakami-universal-vk p.3
See more: chmutov-duzhin-kontsevich-integral p.2
See more: le-murakami-universal-vk p.3
Convention: the coefficients are any commutative ring, a field in the sources; the lines are numbered from `0` and drawn as vertical strands oriented upwards; in a product the first factor is on top, so that along each line the points of the second factor come first and those of the first factor after them. -/
abbrev LinesAlgebra (R : Type*) [CommRing R] (p : ℕ) : Type _ :=
  ChordAlgebra R (Fin p)

/-- The class in `A(p)` of a chord diagram `D` on the `p` lines. -/
noncomputable abbrev LinesAlgebra.cls (R : Type*) [CommRing R] {p : ℕ} (D : Diagram (Fin p)) :
    LinesAlgebra R p :=
  ChordAlgebra.of R (Fin p) D

end StrandChord
