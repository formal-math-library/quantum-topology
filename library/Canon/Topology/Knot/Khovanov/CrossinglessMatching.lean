/-
Crossingless matchings of points on the unit circle.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Path

/-!
# Crossingless matchings of points on the unit circle

Given `2n` distinct points of the unit circle of the plane, a crossingless matching splits them
into `n` pairs in such a way that the two points of each pair can be joined by an arc inside the
closed unit disc, no two of these arcs having a common point.

## Main definition

* `Circle.CrossinglessMatching p`: the crossingless matchings of the points `p 0, …, p (2n - 1)`.
  A matching is recorded by the map `partner` that sends the index of a point to the index of the
  other point of its pair; the arcs are not part of the data, only their existence is asked.

`Sanity.lean` treats the four points `1, i, -1, -i`: they have two crossingless matchings,
`(0 1)(2 3)` and `(0 3)(1 2)`, while `(0 2)(1 3)` is not one, and these are the matchings given by
the combinatorial descriptions `CrossinglessMatching 2` and `Spider.CrossinglessMatching 4`.
-/

/-- A crossingless matching of `2n` distinct points `p 0, …, p (2n - 1)` of the unit circle of the
plane `ℂ`. The points are split into `n` pairs: `partner i` is the index of the point that is
paired with `p i`. The pairs are realised by arcs: the two points of each pair are joined by an
arc lying in the closed unit disc (`γ i` runs from `p i` to `p (partner i)`, and `γ (partner i)`
is the same arc run backwards, so that there are `n` arcs), and the arcs of two different pairs
have no common point.

See more: khovanov-functor-valued-tangles p.2
See more: khovanov-functor-valued-tangles p.12 -/
@[ext]
structure Circle.CrossinglessMatching {n : ℕ} (p : Fin (2 * n) ↪ Circle) where
  /-- The index of the point paired with the point of index `i`. -/
  partner : Fin (2 * n) → Fin (2 * n)
  /-- The partner of the partner of a point is the point itself. -/
  partner_partner (i : Fin (2 * n)) : partner (partner i) = i
  /-- No point is paired with itself. -/
  partner_ne (i : Fin (2 * n)) : partner i ≠ i
  /-- The two points of each pair are joined by an arc in the closed unit disc, and the arcs of
  different pairs do not meet. -/
  exists_arcs : ∃ γ : ∀ i, Path (p i : ℂ) (p (partner i)),
    (∀ i, Function.Injective (γ i) ∧ Set.range (γ i) ⊆ Metric.closedBall 0 1 ∧
      ∀ t, γ (partner i) t = γ i (unitInterval.symm t)) ∧
    ∀ i j, j ≠ i → j ≠ partner i → Disjoint (Set.range (γ i)) (Set.range (γ j))
