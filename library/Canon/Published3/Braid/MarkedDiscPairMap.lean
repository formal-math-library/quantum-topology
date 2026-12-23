import Canon.Braid.Homological.PairConfig
import Canon.Published3.Braid.MarkedDiscMap
import Mathlib.Topology.Homeomorph.Quotient

/-!
# The action of a map of marked discs on pairs

A homeomorphism of the disc that carries the marked points `P` to the marked points `Q` acts on the
pairs of unmarked points, that is, on the configuration spaces from which the homological
representations of the braid groups are made.

## Main definitions

* `Published3.IsMarkedDiscMap.pairMap`: the induced homeomorphism of the spaces of unordered pairs.
-/

namespace Published3.IsMarkedDiscMap

open Braid Metric

variable {P Q : Finset (ball (0 : ℂ) 1)} {h : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1}

/-- The images of two points are distinct and outside `Q` exactly when the two points are distinct
and outside `P`. -/
theorem mem_orderedConfig_iff (hh : IsMarkedDiscMap P Q h)
    (w : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) :
    w ∈ orderedConfig P ↔ (h w.1, h w.2) ∈ orderedConfig Q :=
  (and_congr (hh.2 w.1).not (and_congr (hh.2 w.2).not h.injective.ne_iff)).symm

/-- The **induced map on pairs**: a map `h` of marked discs from `P` to `Q` carries the unordered
pair `{x, y}` of distinct points of the disc outside `P` to the pair `{h x, h y}` of distinct points
outside `Q`.  This is a homeomorphism between the two configuration spaces; for `Q = P` it is the
action of braids from which the Lawrence–Krammer representation is made.

See more: bigelow-braid-groups-linear p.2
Convention: the source has `Q = P`. -/
noncomputable def pairMap (hh : IsMarkedDiscMap P Q h) : PairConfig P ≃ₜ PairConfig Q :=
  Homeomorph.Quotient.congr ((h.prodCongr h).subtype hh.mem_orderedConfig_iff) fun _ _ =>
    (or_congr (h.prodCongr h).injective.eq_iff (h.prodCongr h).injective.eq_iff).symm

end Published3.IsMarkedDiscMap
