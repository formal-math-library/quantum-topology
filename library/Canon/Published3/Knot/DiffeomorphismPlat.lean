import Canon.Published3.Braid.PlaneHalfTwist
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Plat closures of diffeomorphisms of the plane

A braid on `2n` strands is the same as a diffeomorphism of the plane that permutes `2n` points, the
pegs, up to isotopy.  Its plat closure can be made without drawing the braid: `n` trivial caps stand
on the plane, each over two neighbouring pegs, and `n` cups hang below it, which are the mirror
images of the caps, moved by the diffeomorphism.

With four pegs this gives the two-bridge links.  The diffeomorphism is then a product of half
twists, and their numbers are the entries of a continued fraction.  The part below the plane is a
rational tangle.

## Main definitions

* `Published3.platClosure n φ`: the plat closure determined by the diffeomorphism `φ`.
* `Published3.rationalTwist ρ c c' a`: the product of half twists about two points that belongs to
  the continued fraction `a`.
* `Published3.rationalTangle ρ a`: the rational tangle of the continued fraction `a`.
-/

open scoped ContDiff Manifold

namespace Published3

/-- The trivial cap over the pegs `2 * i` and `2 * i + 1` of the real axis: the half circle above
the plane with these two ends.  A point `(w, h)` lies over the point `w` of the plane at the height
`h`. -/
def cap (i : ℕ) : Set (ℂ × ℝ) :=
  {p | p.1.im = 0 ∧ 0 ≤ p.2 ∧ (p.1.re - (2 * i + 1 / 2)) ^ 2 + p.2 ^ 2 = (1 / 2) ^ 2}

/-- The **plat closure** determined by a diffeomorphism `φ` of the plane that permutes the pegs
`0, 1, …, 2n - 1` of the real axis.  Above the plane of height zero it consists of `n` trivial caps,
each over two neighbouring pegs `2i` and `2i + 1`.  Below the plane it is the image of the mirror
images of these caps under `φ`, which acts on every horizontal plane alike.  This is the link in
space; a planar diagram of the plat closure of a braid word is `Braid.platClosure`.

See more: aharonov-jones-landau p.8
See more: bigelow-homological-definition-jones p.3
Convention: the braid is given by a diffeomorphism of the plane with marked points, as in the second source; the plane is `ℂ`, the caps are half circles over pegs numbered from `0`; if `φ` does not permute the pegs, the set is not a link. -/
def platClosure (n : ℕ) (φ : ℂ ≃ₘ[ℝ] ℂ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∃ i < n, ∃ p ∈ cap i,
    x = !₂[p.1.re, p.1.im, p.2] ∨ x = !₂[(φ p.1).re, (φ p.1).im, -p.2]}

/-- The diffeomorphism of the plane that belongs to a continued fraction `[aₙ, …, a₁]`, given as the
list `a` of its entries.  It is a product of powers of half twists about two points in turn, of
which the last factor acts first: `aₙ` clockwise half twists about `c`, then, in the order of the
factors, `aₙ₋₁` counterclockwise half twists about `c'`, `aₙ₋₂` clockwise ones about `c`, and so on.

For the rational tangle of the continued fraction the points NW, NE, SE, SW where the tangle ends
lie in this order on a line, as the pegs `0`, `1`, `2`, `3`.  The point `c = 3 / 2` is the midpoint
of NE and SE, whose half twists are the horizontal crossings, and `c' = 1 / 2` is the midpoint of NW
and NE, whose half twists are the vertical crossings.  When the list has odd length, the tangle is
the image of the two trivial arcs that join NW to NE and SW to SE.

For these four pegs the profile `ρ` has to have an inner radius of at least `1 / 2` and an outer
radius of at most `3 / 2`: the inner disc of a half twist then contains the two pegs that it
exchanges, and the outer disc contains no other peg.

See more: purcell-hyperbolic-knot-theory p.208
Convention: the ball of the tangle is the half space below the plane, which is seen from above; a positive entry gives crossings with an overstrand of positive slope, so the twists are clockwise about `c` and counterclockwise about `c'`. -/
noncomputable def rationalTwist (ρ : TwistProfile) (c c' : ℂ) : List ℤ → ℂ ≃ₘ[ℝ] ℂ
  | [] => Diffeomorph.refl _ ℂ ∞
  | [a] => smoothHalfTwist ρ c (-a)
  | a :: b :: l =>
    ((rationalTwist ρ c c' l).trans (smoothHalfTwist ρ c' b)).trans (smoothHalfTwist ρ c (-a))

/-- Two half circles below the plane over two opposite sides of the square with the corners
`± 1 ± i`: over the vertical sides if `v` is true, over the horizontal sides otherwise.  A point
`(w, h)` lies over or under the point `w` of the plane at the height `h`. -/
def trivialArcs (v : Bool) : Set (ℂ × ℝ) :=
  {p | p.2 ≤ 0 ∧ if v then p.1.re ^ 2 = 1 ∧ p.1.im ^ 2 + p.2 ^ 2 = 1
    else p.1.im ^ 2 = 1 ∧ p.1.re ^ 2 + p.2 ^ 2 = 1}

/-- The **rational tangle** `T(aₙ, …, a₁)` of a continued fraction `[aₙ, …, a₁]`, given as the list
`a` of its entries.  It is the image of two trivial arcs under the product of half twists
`rationalTwist`, which acts on every horizontal plane alike.  The trivial arcs join NW to SW and NE
to SE if `n` is even, and NW to NE and SW to SE if `n` is odd.  The twists are made about the
midpoint `i` of NW and NE and about the midpoint `1` of NE and SE, in turn, and the last ones, which
belong to `aₙ`, about `1`.

The tangle lies in the half space below the plane, and it ends in the corners NW `-1 + i`, NE
`1 + i`, SW `-1 - i` and SE `1 - i` of a square.  For this the profile `ρ` has to have an inner
radius of at least `1` and an outer radius of at most `√5`.

See more: purcell-hyperbolic-knot-theory p.208
Convention: the ball of the tangle is the half space below the plane, which is seen from above; a positive entry gives crossings with an overstrand of positive slope, so the twists are clockwise about `1` and counterclockwise about `i`; the empty list gives the arcs NW-SW and NE-SE. -/
noncomputable def rationalTangle (ρ : TwistProfile) (a : List ℤ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∃ p ∈ trivialArcs (Even a.length), x =
    !₂[(rationalTwist ρ 1 Complex.I a p.1).re, (rationalTwist ρ 1 Complex.I a p.1).im, p.2]}

end Published3
