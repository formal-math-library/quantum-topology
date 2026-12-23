/-
The homogeneous parts of a map of Khovanov chains in the annular grading.
-/
import Canon.Khovanov.AnnularComplex

/-!
# The parts of a map of Khovanov chains in the annular grading

The Khovanov chains of a diagram on the annulus carry the annular grading `k`. The Khovanov
differential and Lee's deformation of it do not keep this grading. Each of them is the sum of two
homogeneous parts: those of the differential have the degrees `0` and `-2`, and those of the
deformation the degrees `0` and `2`. The part of degree `0` of the differential is the
differential of sutured annular Khovanov homology.

## Main definitions

* `Published.Khovanov.annularPart R A r d`: the part of annular degree `r` of an endomorphism `d`
  of the Khovanov chains of the annular diagram `A`.
-/

namespace Published.Khovanov

open KhovanovB Diagram

universe u

/-- The part of annular degree `r` of an endomorphism `d` of the Khovanov chains of an annular
diagram: of the image under `d` of a generator of annular grading `k` it keeps the terms of
annular grading `k + r`.

See more: glw-annular-khovanov-homology p.8
See more: glw-annular-khovanov-homology p.9
See more: glw-annular-khovanov-homology p.10
Convention: the source splits the Khovanov differential and Lee's deformation into their homogeneous parts; the same splitting is given here for every endomorphism, with coefficients in any commutative ring, and each part is named by its degree. -/
def annularPart (R : Type u) [CommRing R] (A : AnnularPD) (r : ℤ)
    (d : Module.End R (EnhancedState A.toPD → R)) : Module.End R (EnhancedState A.toPD → R) :=
  Matrix.vecMulLinear (Matrix.of fun x y =>
    if kDegree A y = kDegree A x + r then d (Pi.single x 1) y else 0)

end Published.Khovanov
