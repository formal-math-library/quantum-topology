/-
The distance of a space that is glued from metric pieces.
-/
import Mathlib.Topology.EMetricSpace.Defs

/-!
# Distances on spaces glued from metric pieces

A space `Z` is glued from metric spaces `X i`, its pieces, by maps `φ i : X i → Z`: points of the
pieces are glued together when they have the same image. With one piece and the quotient map of an
equivalence relation this is the quotient of a metric space.

## Main definitions

* `Published2.Metric.IsChain φ L z w`: a chain of length `L` joins `z` to `w`.
* `Published2.Metric.gluedEDist φ z w`: the distance of `z` and `w` in the glued space.
-/

open scoped ENNReal

namespace Published2.Metric

variable {ι Z : Type*} {X : ι → Type*} [∀ i, PseudoEMetricSpace (X i)]

/-- In the space `Z` glued from the pieces `X i` by the maps `φ i`, a chain of length `L` joins `z`
to `w`. A chain is a finite sequence of steps, each from a point to a point of one of the pieces;
where a step ends and the next one starts are two points that are glued together, or the same point.
The length of the chain is the sum of the distances of the points in its steps.

Original citation: Burago, Burago, Ivanov, A Course in Metric Geometry.
See more: Beran, Rott, Gluing constructions for Lorentzian length spaces, arXiv:2201.09695, Definitions
2.2.1 and 2.2.2
Original citation: Bridson, Haefliger, Metric Spaces of Non-Positive Curvature.
See more: Beran, Rott, Gluing constructions for Lorentzian length spaces, arXiv:2201.09695, Definitions
2.2.1 and 2.2.2
Convention: the sources have one piece, which may be a disjoint union with infinite distances between its parts; the chain without steps, of length `0`, is allowed. -/
inductive IsChain (φ : ∀ i, X i → Z) : ℝ≥0∞ → Z → Z → Prop
  | nil (z : Z) : IsChain φ 0 z z
  | cons {L : ℝ≥0∞} {w : Z} (i : ι) (x y : X i) (h : IsChain φ L (φ i y) w) :
    IsChain φ (edist x y + L) (φ i x) w

/-- The distance of two points of the space `Z` glued from the pieces `X i` by the maps `φ i`: the
infimum of the lengths of the chains that join them. It is `∞` when there are none, and it may be
`0` for different points.

Original citation: Burago, Burago, Ivanov, A Course in Metric Geometry.
See more: Beran, Rott, Gluing constructions for Lorentzian length spaces, arXiv:2201.09695, Definitions
2.2.1 and 2.2.2; Alexander, Kapovitch, Petrunin, Alexandrov geometry, arXiv:1903.08539
Original citation: Bridson, Haefliger, Metric Spaces of Non-Positive Curvature.
See more: Beran, Rott, Gluing constructions for Lorentzian length spaces, arXiv:2201.09695, Definitions
2.2.1 and 2.2.2; Alexander, Kapovitch, Petrunin, Alexandrov geometry, arXiv:1903.08539
Convention: the sources have one piece, which may be a disjoint union with infinite distances between its parts. -/
noncomputable def gluedEDist (φ : ∀ i, X i → Z) (z w : Z) : ℝ≥0∞ :=
  ⨅ (L) (_ : IsChain φ L z w), L

end Published2.Metric
