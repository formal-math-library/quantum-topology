/-
Length metrics.
-/
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Path

/-!
# Length spaces

## Main definitions

* `Published2.Metric.IsLengthSpace X`: the distance of the space `X` is a length metric.
-/

namespace Published2.Metric

/-- The space `X` is a length space, and its distance a length metric: the distance of any two
points is the infimum of the lengths of the paths that join them.

Original citation: Bridson, Haefliger, Metric Spaces of Non-Positive Curvature.
See more: Petrunin, Pure metric geometry: introductory lectures, arXiv:2007.09846, Section 1.I (Length
spaces); Sutherland, 18.786 Number Theory II (Spring 2024), Lecture 2; Druţu, Kapovich, Geometric
Group Theory
Convention: distances may be `∞`, and they are for points that no path joins, the infimum over no paths being `∞`; different points may have distance `0`. -/
def IsLengthSpace (X : Type*) [PseudoEMetricSpace X] : Prop :=
  ∀ x y : X, edist x y = ⨅ γ : Path x y, eVariationOn γ Set.univ

end Published2.Metric
