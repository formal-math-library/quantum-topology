/-
Crossing points of the projection of a link.
-/
import Mathlib.Data.Set.Defs

/-!
# Crossing points of a link projection

A link in a three-manifold `M` is drawn on a surface `F` by a projection `p : M → F`.  The drawing
passes more than once through the points of `F` that lie under two distinct points of the link: its
crossing points.

## Main definitions

* `Published2.LinkProjection.crossings p K`: the crossing points of the projection of `K`.
-/

namespace Published2.LinkProjection

variable {M F : Type*}

/-- The crossing points of the projection `p` of the link `K`, the points of the surface that lie
under two distinct points of the link.

See more: cdm-vassiliev-book p.21
See more: hass-lagarias-pippenger-complexity p.7
Convention: defined for every map `p` and every set `K`, as the set of the multiple points of the projection; for a regular projection these are its transversal double points, the crossings of the source. -/
def crossings (p : M → F) (K : Set M) : Set F :=
  {y | ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ p a = y ∧ p b = y}

end Published2.LinkProjection
