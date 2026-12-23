/-
The meridians of the arcs of a link in Euclidean 3-space, seen from above.
-/
import Canon.Diagram.Projection
import Canon.Knot.Complement
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Meridians of the arcs of a link

Let a link of `ℝ³` be seen from above.  To an arc of the picture belongs an element of the group
of the link, the meridian of the arc, which is its generator in the Wirtinger presentation: from
the eye, which is the base point, go down to the right of the arc, pass under the arc to its left,
and return to the eye.

## Main definitions

* `Published3.IsArcMeridian L i t g`: the element `g` of the group of the link `L` is the meridian
  of the arc through the point `L i t`.
-/

open scoped Manifold
open Diagram

namespace Published3

variable {n : ℕ}

/-- The point `p` of `ℝ³` is seen from above past the link `L`: no point of the link lies at `p` or
vertically above `p`. -/
def IsSeenFromAbove
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (p : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ i t, vertProj (L i t) = vertProj p → L i t 2 < p 2

/-- The straight arrow from `p` to `q` passes under the strand of the link `L` at the point `L i t`,
from the right of the strand to its left, and under no other point of the link.  Some inner point of
the arrow lies vertically below `L i t`, no other point of the link lies on the arrow or vertically
above it, and seen from above the arrow points to the left of the direction of the strand. -/
def IsArrowUnder
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) (t : ℝ) (p q : EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∃ s ∈ Set.Ioo (0 : ℝ) 1,
    vertProj (AffineMap.lineMap p q s) = vertProj (L i t) ∧ AffineMap.lineMap p q s 2 < L i t 2) ∧
  (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ j u, vertProj (L j u) = vertProj (AffineMap.lineMap p q s) →
    AffineMap.lineMap p q s 2 ≤ L j u 2 → L j u = L i t) ∧
  0 < planeDet (vertProj (deriv (L i) t)) (vertProj (q - p))

/-- The element `g` of the group of the link `L` in `ℝ³`, at the base point `x`, is the *meridian*
of the arc of `L` through the point `L i t`, the generator that belongs to this arc in the Wirtinger
presentation.  The link is looked at from above, and the base point is a point that can be seen from
there, like an eye high over the link.  The meridian is the class of a loop in three parts: from `x`
to the tail of a straight arrow, along the arrow, and back from its head to `x`.  The arrow passes
under the strand at the point `L i t`, from right to left, and under nothing else; the other two
parts never pass under the link.

See more: clay-rolfsen-ordered-groups p.45
See more: clay-rolfsen-ordered-groups p.46
See more: purcell-hyperbolic-knot-theory p.328
Convention: the ways between the base point and the arrow are any paths that do not pass under the link, not only straight lines; they are all homotopic. The link lies in `ℝ³` and is seen along the third axis. -/
def IsArcMeridian
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) (t : ℝ) {x : L.complement} (g : FundamentalGroup L.complement x) : Prop :=
  ∃ (p q : L.complement) (a : Path x p) (b : Path p q) (c : Path q x),
    (∀ s, IsSeenFromAbove L (a s)) ∧ (∀ s, IsSeenFromAbove L (c s)) ∧
    (∀ s, (b s : EuclideanSpace ℝ (Fin 3)) = AffineMap.lineMap p.1 q.1 (s : ℝ)) ∧
    IsArrowUnder L i t p q ∧
    g = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (a.trans (b.trans c)))

end Published3
