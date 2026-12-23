import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Set.Basic

/-!
# The faces of the compactified configuration space

Let `M` be a closed manifold with a marked point `∞`.  The space of configurations of finitely many
distinct points of `M` other than `∞` is compactified by blowing up the places where some of the
points come together or tend to `∞`.  The result is a manifold with corners, with one face of
codimension one for each set of at least two of the points and `∞`.  These sets stand here for the
faces.

## Main definitions

* `Published3.CollisionFace V`: the index sets of the faces, for points named by `V`.
* `Published3.CollisionFace.diagonal`: the diagonal that is blown up to a face.
* `Published3.CollisionFace.IsPrincipal`, `Published3.CollisionFace.IsAnomalous`,
  `Published3.CollisionFace.IsInfinite`: the kinds of faces.
-/

namespace Published3

/-- The index set of a **face of codimension one** of the compactified space of configurations of
distinct points, named by `V`, in a closed manifold with a marked point `∞`: the set `A` of those of
the points and `∞` that come together in the face, which has at least two members.  These sets
characterise the faces.  The point `∞` is written `none` and the point `v` is written `some v`.

See more: thurston-integral-expressions-vassiliev p.7
See more: thurston-integral-expressions-vassiliev p.26 ; watanabe-smale-conjecture-disproof p.11
Convention: the point `∞` counts as one of the points that may come together, as in Watanabe's infinite faces; D. Thurston's faces are the others. -/
@[ext]
structure CollisionFace (V : Type*) where
  /-- The points, among them possibly `∞`, that come together. -/
  colliding : Finset (Option V)
  /-- At least two points come together. -/
  one_lt_card : 1 < colliding.card

namespace CollisionFace

variable {V M : Type*} (F : CollisionFace V)

/-- The **diagonal** that is blown up to the face: the families `x` of points of `M`, with `p` as
the marked point `∞`, in which those of the points and `∞` coincide that come together in the face.

See more: kuperberg-thurston-perturbative-3-manifold p.10 ; kuperberg-thurston-perturbative-3-manifold p.12 -/
def diagonal (p : M) : Set (V → M) :=
  {x | ∀ i ∈ F.colliding, ∀ j ∈ F.colliding, i.elim p x = j.elim p x}

/-- The face is the **principal face** of the points `v` and `w`: exactly these two points come
together, away from `∞`.

See more: thurston-integral-expressions-vassiliev p.26 -/
def IsPrincipal (v w : V) : Prop :=
  ∀ i, i ∈ F.colliding ↔ i = some v ∨ i = some w

/-- The face is the **anomalous face**: all the points come together, away from `∞`.

See more: watanabe-smale-conjecture-disproof p.9 -/
def IsAnomalous : Prop :=
  ∀ i, i ∈ F.colliding ↔ i ≠ none

/-- The face is an **infinite face**: `∞` is among the points that come together, so that some of
the points tend to `∞`.

See more: watanabe-smale-conjecture-disproof p.9 ; watanabe-smale-conjecture-disproof p.11 -/
def IsInfinite : Prop :=
  none ∈ F.colliding

end CollisionFace

end Published3
