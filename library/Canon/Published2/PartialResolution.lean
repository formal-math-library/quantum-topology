/-
Partial resolutions of a link diagram.
-/
import Canon.Diagram.Resolve

/-!
# Partial resolutions

A state of a link diagram smooths all its crossings. Smoothing some of them only gives a diagram
with fewer crossings, a partial smoothing or *resolvent* of the diagram.

## Main definition

* `Published2.PartialResolution.IsResolvent D s R`: the diagram `R` is the resolvent of `D` in which
  the crossings are smoothed at which `s` prescribes a smoothing.
-/

namespace Published2.PartialResolution

open Diagram

/-- Let `s` prescribe smoothings at some crossings of the link diagram `D`: the `A`-smoothing at the
crossings `c` with `s c = some false`, the `B`-smoothing at those with `s c = some true`, and
nothing at the others. The diagram `R` is the *resolvent* of `D` for `s`: it is obtained from `D` by
smoothing these crossings one after the other, and its crossings are the crossings of `D` that are
left.

See more: politarczyk-equivariant-jones-polynomials p.8
Convention: any plane diagram, periodic or not; the `A`-smoothing is the `0`-smoothing, the `B`-smoothing the `1`-smoothing, `none` the value `x`; the crossings are smoothed in any order, which does not change `R`; the ones left keep their order. -/
inductive IsResolvent : (D : PD) → (D.Crossing → Option Bool) → PD → Prop
  /-- If there is nothing to smooth, the resolvent is the diagram. -/
  | refl {D : PD} {s : D.Crossing → Option Bool} (h : ∀ c, s c = none) : IsResolvent D s D
  /-- Otherwise one smooths a crossing, and then the other ones. -/
  | resolve {D : PD} {s : D.Crossing → Option Bool} {R : PD} (c : D.Crossing) (b : Bool)
      (hc : s c = some b) (h : IsResolvent (D.resolve c b) (fun x => s (PD.skip c x)) R) :
      IsResolvent D s R

end Published2.PartialResolution
