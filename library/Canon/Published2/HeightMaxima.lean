/-
The maxima of the height on a knot or link in Euclidean 3-space.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.LocalExtr

/-!
# Maxima of a link

The bridge number of a link in `ℝ³` is the least number of maxima that the height, the third
coordinate, has on a link of the isotopy class.  This file defines the set of these maxima.

## Main definitions

* `Published2.HeightMaxima.maxima K`: the maxima of the height on the link `K`.
-/

namespace Published2.HeightMaxima

/-- The **maxima** of a link `K` in `ℝ³`: the points of the link at which the height, the third
coordinate, restricted to `K` has a local maximum.

See more: scharlemann-thin-position p.5
Convention: a link is given by the set of its points; where the height is constant on a piece of the link, the points inside that piece are maxima. -/
def maxima (K : Set (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p ∈ K | IsLocalMaxOn (fun q => q 2) K p}

end Published2.HeightMaxima
