import Canon.Khovanov.AnnularComplex

/-!
# Generators of the sutured Khovanov complex of a tangle

Let the path from `X` to `O` meet an annular diagram in `n` points.  Cut along this path, the
diagram is that of a balanced tangle on `n` strands, and the sutured Khovanov complex of the tangle
is the quotient of the Khovanov complex of the diagram by the generators of annular grading less
than `n`.  No generator has a higher grading, so that the generators of grading `n` remain.

## Main definitions

* `Published2.SuturedKhovanov.tangleGenerators A`: the generators of annular grading `n`.
-/

namespace Published2.SuturedKhovanov

/-- The generators of the sutured Khovanov complex of a balanced tangle, read off an annular diagram
`A` of its closure: the generators of the Khovanov complex of `A` whose annular grading is the
number of strands of the tangle, that is, of points in which the path from `X` to `O` meets the
diagram.

See more: grigsby-ni-sutured-khovanov-homology p.5
Convention: the tangle is what remains of the closure when the annulus is cut along the path from `X` to `O`. -/
def tangleGenerators (A : Diagram.AnnularPD) : Set (KhovanovB.EnhancedState A.toPD) :=
  {x | KhovanovB.kDegree A x = A.gamma.length}

end Published2.SuturedKhovanov
