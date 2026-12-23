import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Finite.Defs

/-!
# Oriented 1-cobordisms between signed points

A compact oriented 1-manifold is a finite disjoint union of oriented arcs and oriented circles.
As a cobordism between two finite sets of signed points it is recorded here by its components:
the arcs, each with the boundary point where it starts (its tail) and the boundary point where
it ends (its head), and the circles. For the standard sets of signed points `n`, with `2 n`
points, the cobordisms from `n` to `m` are the `(m, n)`-cobordisms.

`Sanity.lean` classifies these cobordisms up to isomorphism by the matching of the boundary
points and the number of circles, and so identifies them with `StdCobordism`, which records
that normal form.
-/

/-- An oriented 1-cobordism from the signed points `(K, εK)` (its source, drawn at the bottom)
to the signed points `(L, εL)` (its target, drawn at the top), as a compact oriented 1-manifold
given by its components: a finite set of arcs and a finite set of circles. Each arc runs from
its tail to its head, two points of the boundary `K ⊔ L`, and every boundary point is an end of
exactly one arc. The signs follow the rule for oriented tangles: a boundary point has sign `1`
when its arc points upward near it, that is, when it is a tail in the source or a head in the
target, and sign `-1` when its arc points downward near it. The sets `K` and `L` need not have
as many plus points as minus points.
See more: khovanov-functor-valued-tangles p.63 -/
structure OrientedOneCobordism {K L : Type*} (εK : K → ℤˣ) (εL : L → ℤˣ) where
  /-- The arc components. -/
  Arc : Type
  /-- The circle components. -/
  Circle : Type
  /-- There are finitely many arcs. -/
  finite_arc : Finite Arc
  /-- There are finitely many circles. -/
  finite_circle : Finite Circle
  /-- The boundary point at which an arc starts. -/
  tail : Arc → K ⊕ L
  /-- The boundary point at which an arc ends. -/
  head : Arc → K ⊕ L
  /-- Every boundary point is the tail or the head of exactly one arc. -/
  bijective_ends : Function.Bijective (Sum.elim tail head)
  /-- An arc starts at a plus point of the source or at a minus point of the target. -/
  sign_tail (a : Arc) : Sum.elim εK (-εL) (tail a) = 1
  /-- An arc ends at a minus point of the source or at a plus point of the target. -/
  sign_head (a : Arc) : Sum.elim εK (-εL) (head a) = -1

namespace OrientedOneCobordism

variable {K L : Type*} {εK : K → ℤˣ} {εL : L → ℤˣ}

instance (c : OrientedOneCobordism εK εL) : Finite c.Arc :=
  c.finite_arc

instance (c : OrientedOneCobordism εK εL) : Finite c.Circle :=
  c.finite_circle

/-- The signs of the standard set of signed points `n`: `2 n` points in a row, the first `n` of
them with sign `1` and the last `n` with sign `-1`, so that the plus points are to the left of
the minus points. -/
def standardSign (n : ℕ) (i : Fin (2 * n)) : ℤˣ :=
  bif decide ((i : ℕ) < n) then 1 else -1

/-- An `(m, n)`-cobordism: an oriented 1-cobordism whose source is the standard set of signed
points `n` and whose target is the standard set of signed points `m`.
See more: khovanov-functor-valued-tangles p.63 -/
abbrev Standard (m n : ℕ) : Type 1 :=
  OrientedOneCobordism (standardSign n) (standardSign m)

/-- A 1-cobordism is basic when none of its components is a circle.
See more: khovanov-functor-valued-tangles p.63 -/
def IsBasic (c : OrientedOneCobordism εK εL) : Prop :=
  IsEmpty c.Circle

end OrientedOneCobordism
