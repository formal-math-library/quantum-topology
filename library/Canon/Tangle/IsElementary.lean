/-
Elementary tangles, after Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev knot invariants,
§1.7.5: the tangles that are equivalent to a vertical strand, to a crossing, to a cap or to a
cup.
-/
import Canon.Tangle.Elementary
import Canon.Tangle.Isotopy

/-!
# Elementary tangles

The pieces from which tangles are built are the vertical strand, the two crossings, the cap and
the cup. A tangle is elementary when it is equivalent to one of these pieces. The list depends on
whether tangles are taken with or without the directions of their strands: there are five
elementary unoriented tangles and eight elementary oriented ones.

## Main definition

* `TangleB.IsElementary oriented T`: the tangle `T` is elementary, as an oriented tangle for
  `oriented = true` and as an unoriented tangle for `oriented = false`.
-/

namespace TangleB

/-- The tangle `T` is an elementary tangle: it is equivalent to one of the following tangles.

* The strand `id`: one vertical strand from the bottom to the top, directed upwards, or the same
  strand directed downwards, which is `id*`.
* The crossings `X₊` and `X₋`: two strands that join two end points on the bottom to two end
  points on the top and cross once. In `X₊` the strand that starts at the lower left end point is
  the over-strand, and in `X₋` it is the under-strand.
* The cap `max`: one arc with both end points on the bottom and a single local maximum of the
  height, directed from left to right or from right to left.
* The cup `min`: one arc with both end points on the top and a single local minimum of the
  height, directed from left to right or from right to left.

For `oriented = true` this is the list of the elementary oriented tangles: the two strands of
`X₊` and of `X₋` are both directed upwards, so there are eight of them up to equivalence, namely
`id`, `id*`, `X₊`, `X₋`, two caps and two cups. For `oriented = false` it is the list of the five
elementary unoriented tangles `id`, `X₊`, `X₋`, `max`, `min`: the directions of the strands of
`T` play no role, and the strands of a crossing may be directed in any way.

Two tangles are equivalent when they are isotopic after a rescaling of the box of one of them.

See more: cdm-vassiliev-book p.31
See more: cdm-vassiliev-book p.31
Convention: one predicate for both lists: `true` gives the eight oriented, `false` the five unoriented elementary tangles, directions of strands then ignored; equivalence is `TangleB.IsotopicB`, whose fixed-end step compares tangles up to `TangleB.IsReparam`, hence up to a permutation of the arcs, so the numbering of the arcs of `T` is immaterial. -/
inductive IsElementary (oriented : Bool) : {a c : ℕ} → TangleB a c → Prop
  /-- A tangle equivalent to `id` or to `id*`. -/
  | strand (down : Bool) {T : TangleB 1 0} (h : T.IsotopicB (strands [down])) :
      IsElementary oriented T
  /-- A tangle equivalent to `X₊` or to `X₋`, with both strands directed upwards in the
  oriented case. -/
  | cross (pos up₀ up₁ : Bool) {T : TangleB 2 0}
      (hup : oriented = true → up₀ = true ∧ up₁ = true)
      (h : T.IsotopicB (crossing pos up₀ up₁)) : IsElementary oriented T
  /-- A tangle equivalent to a cap. -/
  | max (rightward : Bool) {T : TangleB 1 0} (h : T.IsotopicB (cap rightward)) :
      IsElementary oriented T
  /-- A tangle equivalent to a cup. -/
  | min (rightward : Bool) {T : TangleB 1 0} (h : T.IsotopicB (cup rightward)) :
      IsElementary oriented T

end TangleB
