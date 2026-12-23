/-
Base points of the spaces of flat tangles: one flat tangle without circles in each circle-free
component, chosen compatibly with the flip.
-/
import Canon.Topology.Knot.Khovanov.TemperleyLieb.Flat

/-!
# Base points of the spaces of flat tangles

Khovanov's rings `Hⁿ` and the bimodules of flat tangles are built over sets `Bᵐₙ` of base points:
one flat tangle without circles from each connected component of the space of flat tangles with
`2 n` end points on the bottom line and `2 m` on the top line that consists of flat tangles
without circles, the choices for the different pairs of indices being compatible with the flip
`W` of the strip.

## Main definitions

* `FlatTangle.IsCircleFreeTransversal S`: the family `S` of sets of flat tangles holds exactly one
  point of each circle-free component, and nothing else.
* `FlatTangle.IsFlipStable S`: the flip maps the pictures in `S m n` onto the pictures in `S n m`.
* `FlatTangle.BasePoints`: a choice of base points, the family of the sets `Bᵐₙ`.
-/

open Set

namespace FlatTangle

/-- The family `S`, a set `S m n` of flat `(m, n)`-tangles for all `m` and `n`, **holds exactly
one point of each circle-free component**: every member of `S m n` is a flat tangle without
circles, and the connected component of every flat `(m, n)`-tangle without circles, in the space
of flat `(m, n)`-tangles, contains exactly one member of `S m n`. -/
def IsCircleFreeTransversal (S : ∀ m n : ℕ, Set (FlatTangle m n)) : Prop :=
  (∀ m n, ∀ b ∈ S m n, HasNoCircles b.carrier) ∧
    ∀ m n (T : FlatTangle m n), HasNoCircles T.carrier →
      ∃! b, b ∈ S m n ∧ b ∈ connectedComponent T

/-- The family `S`, a set `S m n` of flat `(m, n)`-tangles for all `m` and `n`, is **stable under
the flip** `W`: for all `m` and `n` the reflection of the strip in the line of height `1 / 2`
maps the set of the pictures of the members of `S m n` onto the set of the pictures of the
members of `S n m`. -/
def IsFlipStable (S : ∀ m n : ℕ, Set (FlatTangle m n)) : Prop :=
  ∀ m n, flip '' ((fun b : FlatTangle m n => b.carrier) '' S m n) =
    (fun b : FlatTangle n m => b.carrier) '' S n m

/-- A choice of **base points** of the spaces of flat tangles (Khovanov): for all `m` and `n` a
set `points m n` of flat tangles with `2 * n` end points on the bottom line and `2 * m` on the
top line, made for all pairs of indices together, such that

* every base point is a flat tangle without circles, and every connected component of the space
  of flat `(m, n)`-tangles that consists of flat tangles without circles contains exactly one
  element of `points m n`;
* the flip `W`, which reflects a flat tangle in the line of height `1 / 2`, maps `points m n`
  onto `points n m`.

See more: khovanov-functor-valued-tangles p.11
Convention: `points m n` is the source's set of base points with lower index `n` and upper index `m`, a set of flat tangles with `2 * n` end points on the bottom and `2 * m` on the top line; `W` is `FlatTangle.flip`, acting on pictures; components are those of the space `FlatTangle m n`. -/
structure BasePoints where
  /-- The set of base points among the flat `(m, n)`-tangles. -/
  points : ∀ m n : ℕ, Set (FlatTangle m n)
  /-- There is exactly one base point in each circle-free component, and no other base point. -/
  isCircleFreeTransversal : IsCircleFreeTransversal points
  /-- The flip maps the base points among the flat `(m, n)`-tangles onto those among the flat
  `(n, m)`-tangles. -/
  isFlipStable : IsFlipStable points

end FlatTangle
