import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Category.TopCat.Basic

/-!
# The standard `k`-component circle

The space `C_k = S¹ × {1, …, k}` of `k` disjoint circles, as an object of the category of
topological spaces.
-/

open Metric

/-- The **standard `k`-component circle** `C_k = S¹ × {1, …, k}`, as a topological space: the
product of the circle `S¹`, the unit sphere of the Euclidean plane, with the discrete space of `k`
labels; equivalently, the disjoint union of `k` copies `S¹ × {i}` of the circle, one for each
label `i`.

See more: juhasz-tqft-via-surgery p.31
See more: juhasz-tqft-via-surgery p.31
Convention: the labels `1, …, k` are the elements `0, …, k - 1` of `Fin k`, and `S¹` is the unit sphere of `EuclideanSpace ℝ (Fin 2)`. -/
def TopCat.standardCircle (k : ℕ) : TopCat.{0} :=
  TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Fin k)
