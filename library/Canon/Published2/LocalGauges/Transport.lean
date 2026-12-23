/-
The parallel transport of a flat structure given by local gauges.
-/
import Canon.Lemmas.Links2.LocalGauges.Parallel
import Canon.Topology.PathTransport

/-!
# Parallel transport of a flat structure

A flat structure on the trivial principal `G`-bundle over a space `X`, given by local gauges, has
a parallel section along every path, unique up to a constant factor on the left.  The quotient of
its values at the two ends is the parallel transport, or holonomy, of the path.  It depends on the
homotopy class of the path alone, so it is a path transport.

## Main definition

* `Published2.LocalGauges.transport A`: the parallel transport of the flat structure `A`.
-/

universe u v w

namespace Published2.LocalGauges

variable {ι : Type w} {X : Type u} [TopologicalSpace X] {G : Type v} [Group G]

/-- The **parallel transport**, or holonomy, of a flat structure given by local gauges, as a path
transport: a path goes to `(s 0)⁻¹ * s 1` for a parallel section `s` along it.  All parallel
sections along the path give the same element, since they differ by a constant factor on the left,
and homotopic paths give the same element.  The parallel section with value `1` at the start of
the path has the transport as its value at the end.

See more: standard textbooks
See more: standard textbooks
Convention: for a flat connection `A = g⁻¹ dg` the transport from `x` to `y` is `(g x)⁻¹ * g y`, and paths in a row have the product of their transports in the order in which they are run through. -/
noncomputable def transport (A : LocalGauges ι X G) : PathTransport X G where
  toFun γ := ((A.exists_isParallel γ).choose 0)⁻¹ * (A.exists_isParallel γ).choose 1
  map_trans γ γ' := (A.exists_isParallel (γ.trans γ')).choose_spec.inv_mul_trans
    (A.exists_isParallel γ).choose_spec (A.exists_isParallel γ').choose_spec
  map_homotopic h := (A.exists_isParallel _).choose_spec.inv_mul_eq
    (A.exists_isParallel _).choose_spec h

end Published2.LocalGauges
