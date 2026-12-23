/-
The sign that an edge assignment of odd Khovanov homology must have around a face.
-/
import Canon.Khovanov.Odd.SignAssignment

/-!
# The signs prescribed for the faces of the odd Khovanov cube

The differential of odd Khovanov homology needs a sign on every edge of the cube of resolutions.
The product of the four signs around a square face is not free: it is prescribed by the type of
the face, in one of two ways.

## Main definitions

* `Published3.oddFaceSign a y f`: the product of the signs around the face `f` that the edge
  assignments of type `X` or of type `Y` must have.
-/

open Diagram OddKhovanov

namespace Published3

open Classical in
/-- The **sign prescribed for a face** `f` of the cube of resolutions of odd Khovanov homology:
the product of the signs of its four edges in an edge assignment.  It is `1`, so the face is
even, for a face of type `A`, whose two composites anticommute, and `-1`, so the face is odd, for
one of type `C`, whose two composites commute.  For the two types of faces with vanishing
composites there are two conventions: the assignments of type `X` make the faces of type `X` even
and those of type `Y` odd, and the assignments of type `Y` do the opposite.

See more: ors-odd-khovanov-homology p.6
Convention: `y = false` stands for the edge assignments of type `X` and `y = true` for those of type `Y`. -/
noncomputable def oddFaceSign {D : PD} (a : Arrows D) (y : Bool) (f : Face D) : ℤˣ :=
  if IsTypeA a f ∨ (if y then IsTypeY a f else IsTypeX a f) then 1 else -1

end Published3
