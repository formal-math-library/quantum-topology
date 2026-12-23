/-
The relations of a lens space in the skein algebra of the torus.
-/
import Canon.Lemmas.FurtherNotions.LensSkein.TorusFlip
import Canon.Skein.SolidTorus

/-!
# The relations of a lens space in the skein algebra of the torus

The lens space `L(p, q)` is the union of two solid tori glued along their boundary tori by an
integer matrix `(a p; b q)` of determinant `-1`.  Every link of the lens space can be pushed off the
two cores, into the thickened torus, so the skein module of the lens space is a quotient of the
skein algebra of the torus.  The relations are those which hold in one of the two solid tori.

## Main definitions

* `Published2.LensIdeal.lensIdeal R A h`: the submodule of these relations.
-/

open FurtherNotions Skein

namespace Published2.LensIdeal

variable (R : Type*) [CommRing R] (A : Rˣ) {a b p q : ℤ}

/-- The relations of the lens space `L(p, q)` in the Kauffman bracket skein algebra of the torus:
the submodule spanned by the elements which vanish in the skein module of the solid torus and by
their images under the map that the gluing of the two solid tori induces on the skein algebra of the
torus.  The torus is the boundary of the second solid torus, and the gluing carries the curve
`(m, n)` of the boundary of the first to the curve `(a m + p n, b m + q n)`.

The quotient by this submodule is the Kauffman bracket skein module of the lens space.

See more: standard textbooks
Convention: the gluing matrix `(a p; b q)` has determinant `-1`, and the curve `(0, 1)` bounds a disc in either solid torus. -/
noncomputable def lensIdeal (h : a * q - b * p = -1) :
    Submodule R (SkeinAlgebra Surface.torusOrientation R A) :=
  LinearMap.ker (solidTorusPush R A) ⊔
    (LinearMap.ker (solidTorusPush R A)).map
      (SkeinModule.map (thickenedOrientation Surface.torusOrientation)
        (thickenedOrientation Surface.torusOrientation) R A (torusFlipDiffeomorph h))

end Published2.LensIdeal
