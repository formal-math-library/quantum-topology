import Canon.GroupCohomology.AbelianCocycle
import Canon.Lemmas.AbelianCocycle.Basic

/-!
# The external product of abelian 3-cocycles

An abelian 3-cocycle `(ω, c)` on an abelian group describes a pointed braided category, that of
the graded vector spaces with associator `ω` and braiding `c`. The Deligne product of two such
categories is again of this kind: its simple objects form the product of the two groups, and its
abelian 3-cocycle is the external product defined here.

## Main definition

* `Published.PointedBraided.externalProduct ζ ξ`: the external product of two abelian 3-cocycles.
-/

namespace Published.PointedBraided

open groupCohomology

variable {G H A : Type*} [CommGroup G] [CommGroup H] [CommGroup A]

/-- The external product of an abelian 3-cocycle `(ω, c)` on `G` and an abelian 3-cocycle
`(ω', c')` on `H`, both with values in the abelian group `A`. It is the abelian 3-cocycle on the
product group `G × H` whose associator component sends `(a, a')`, `(b, b')`, `(d, d')` to
`ω a b d * ω' a' b' d'` and whose braiding component sends `(a, a')`, `(b, b')` to
`c a b * c' a' b'`. Its quadratic form is the direct sum of the quadratic forms `c a a` and
`c' a' a'`.

Convention: the direct sum of two quadratic forms is taken on the abelian 3-cocycles that represent them.

See more: standard notion (A. Joyal and R. Street, Braided tensor categories, Section 3)
See more: fsv-bicategories-boundary-conditions p.25 -/
def externalProduct (ζ : mulAbelianCocycles₃ G A) (ξ : mulAbelianCocycles₃ H A) :
    mulAbelianCocycles₃ (G × H) A :=
  ⟨(fun a b d => ζ.1.1 a.1 b.1 d.1 * ξ.1.1 a.2 b.2 d.2,
      fun a b => ζ.1.2 a.1 b.1 * ξ.1.2 a.2 b.2),
    (ζ.2.comp (MonoidHom.fst G H)).mul (ξ.2.comp (MonoidHom.snd G H))⟩

end Published.PointedBraided
