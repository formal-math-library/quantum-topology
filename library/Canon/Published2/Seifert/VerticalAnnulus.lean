import Canon.Manifold3.SeifertFibred
import Canon.TopManifold.Boundary
import Mathlib.Topology.UnitInterval

/-!
# Vertical annuli in Seifert fibred spaces

A surface in a Seifert fibred space is vertical if it is a union of fibres
(`Published3.Seifert.IsVertical`). Compact surfaces of this kind are annuli, tori, Möbius bands and Klein
bottles. A Seifert fibred space with several boundary tori is cut into simpler ones along vertical annuli
that run from one of these tori to another.

## Main definitions

* `Published2.Seifert.IsVerticalBand S e`: the map `e` is a thickened vertical annulus between two
  components of the boundary.
-/

open Manifold3

namespace Published2.Seifert

variable {M : Type*} [TopologicalSpace M]

/-- The map `e` is a **thickened vertical annulus that connects two boundary components** of a Seifert
fibred space `M`. It embeds the product of the annulus `S¹ × [0, 1]` with an interval in `M` and carries
each circle `S¹ × {(s, t)}` onto a fibre. The two ends of the band, `s = 0` and `s = 1`, lie on different
components of the boundary of `M`, and all its other points lie in the interior of `M`. If `M` is compact,
the components of its boundary are tori.

See more: boyer-clay-foliations-orders-representations p.29
Convention: the annulus is given with a parametrised product neighbourhood, along which `M` can be cut open; the annulus itself is the part `t = 1 / 2`. -/
structure IsVerticalBand (S : SeifertFibration M) (e : Circle × unitInterval × unitInterval → M) :
    Prop where
  isEmbedding : Topology.IsEmbedding e
  /-- The circles go onto fibres. -/
  range_mem_classes (p : unitInterval × unitInterval) : Set.range (fun z => e (z, p)) ∈ S.fibres.classes
  /-- The boundary of `M` meets the band in the two ends. -/
  mem_boundary_iff (x : Circle × unitInterval × unitInterval) :
    e x ∈ TopManifold.boundary 3 M ↔ x.2.1 = 0 ∨ x.2.1 = 1
  /-- The ends lie on different components of the boundary. -/
  notMem_component (x y : Circle × unitInterval × unitInterval) : x.2.1 = 0 → y.2.1 = 1 →
    e y ∉ connectedComponentIn (TopManifold.boundary 3 M) (e x)

end Published2.Seifert
