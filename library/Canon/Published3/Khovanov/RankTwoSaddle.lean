/-
The chain map of a saddle for a rank two Frobenius system.
-/
import Canon.Khovanov.RankTwoCube
import Canon.Khovanov.Saddle

/-!
# The saddle map for the algebra `R[X]/(X² - hX - t)`

A rank two Frobenius system over the commutative ring `R` gives a complex of `R`-modules to every
link diagram: at each vertex of the cube of smoothings stands a tensor power of the algebra
`A = R[X]/(X² - hX - t)`, and each edge of the cube is the multiplication or the comultiplication
of `A` on the circles that it merges or splits.  A saddle between two diagrams is the passage
between the two smoothings of a crossing.  At every vertex of the cube of the other crossings it
merges two circles or splits one, and its chain map is again the multiplication or the
comultiplication.

## Main definitions

* `Published3.rankTwoEdgeMap h t D c`: the maps of the edges of the cube of `D` that change the
  crossing `c`, without signs, as one linear map;
* `Published3.rankTwoSaddleMap h t D c`: the chain map of the saddle from the `0`-smoothing of the
  crossing `c` of `D` to its `1`-smoothing.
-/

namespace Published3

open Diagram KhovanovB

universe u

variable {R : Type u} [CommRing R]

/-- The maps of the edges of the cube of smoothings of `D` that change the crossing `c`, for the
algebra `A = R[X]/(X² - hX - t)` and without signs, as one linear map on the chains of `D`.  On
the chains over a smoothing with the 0-smoothing at `c` it multiplies the labels of two circles
that merge when `c` is changed, applies the comultiplication `Δ 1 = 1 ⊗ X + X ⊗ 1 - h (1 ⊗ 1)`,
`Δ X = X ⊗ X + t (1 ⊗ 1)` to the label of a circle that splits, and keeps the labels of the other
circles; the chains over a smoothing with the 1-smoothing at `c` go to zero.

See more: khovanov-link-homology-frobenius p.3
Convention: a tensor power of `A` is given by its basis, the labellings of the circles by `1` (`false`) and `X` (`true`); the maps of all the edges that change `c` are taken together. -/
def rankTwoEdgeMap (h t : R) (D : PD) (c : D.Crossing) :
    (EnhancedState D → R) →ₗ[R] (EnhancedState D → R) :=
  Matrix.vecMulLinear (Matrix.of fun x y => rankTwoEdgeCoeff h t D c x y)

/-- The **chain map of a saddle** for the algebra `A = R[X]/(X² - hX - t)`.  The saddle is given by
a crossing `c` of a diagram `D`: it leads from the diagram `D.resolve c false`, with the
0-smoothing in the place of `c`, to `D.resolve c true`, with the 1-smoothing.  Over every smoothing
of the other crossings it merges two circles, whose labels are multiplied in `A`, or splits one
circle, to whose label the comultiplication of `A` is applied; the labels of the other circles are
kept, and there are no signs.

See more: rasmussen-slice-genus p.10
See more: khovanov-link-homology-frobenius p.5
Convention: the two diagrams of a saddle are the two smoothings of a crossing put into its disc; the complexes are taken before the shifts by the numbers of positive and negative crossings; `h` and `t` are any elements of any commutative ring, and Rasmussen's page has `h = 0`, `t = 1`. -/
def rankTwoSaddleMap (h t : R) (D : PD) (c : D.Crossing) :
    (EnhancedState (D.resolve c false) → R) →ₗ[R] (EnhancedState (D.resolve c true) → R) :=
  resolvePart R D c true ∘ₗ rankTwoEdgeMap h t D c ∘ₗ resolveIncl R D c false

end Published3
