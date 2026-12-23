import Canon.Skein.Link.Framed

/-!
# Boundary points of the unit square

The endpoints of a tangle in the thickened square `(I × I) × [-1, 1]` lie over the boundary of
`I × I`. This file defines that boundary as a subset of `I × I`.
-/

namespace Canon.Skein

open unitInterval

/-- The set of points of the square `I × I` at least one of whose coordinates is `0` or `1`,
that is, the boundary of the square. -/
def squareBoundary : Set (I × I) :=
  {z | z.1 = 0 ∨ z.1 = 1 ∨ z.2 = 0 ∨ z.2 = 1}

end Canon.Skein
