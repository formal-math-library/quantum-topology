import Mathlib.Topology.FiberBundle.Trivialization
import Mathlib.Topology.UnitInterval

/-!
# `I`-bundles

An *`I`-bundle* is a locally trivial fibre bundle whose fibre is the closed unit interval
`I = [0, 1]`.  In three-manifold topology a manifold `M` is called an `I`-bundle over a surface
`F` (Waldhausen's "line bundle") when there is such a bundle projection `M → F`: the product
`F × I` is one, and so are the twisted `I`-bundles, for instance the Möbius band over the circle
or the orientable `I`-bundle over the Klein bottle.

This file states the notion for a map between arbitrary topological spaces, in the style of
Mathlib's `IsCoveringMap`, on top of Mathlib's local trivialisations `Bundle.Trivialization`.

## Main definition

* `IsIBundle p`: the map `p : E → B` is a locally trivial bundle with fibre `unitInterval`.
-/

open Bundle

/-- The map `p : E → B` is an **`I`-bundle**: a locally trivial fibre bundle whose fibre is the
closed unit interval `[0, 1]`.  That is, every point `b` of the base `B` lies in the base set `U`
of a local trivialisation of `p`, an open set over which `p` looks like the projection
`U × [0, 1] → U`.  Nothing is asked of the transition maps beyond continuity, so twisted bundles
such as the Möbius band over the circle are included.  A space `M` is an `I`-bundle over `F` when
some `p : M → F` satisfies `IsIBundle p`.

See more: standard textbooks -/
def IsIBundle {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] (p : E → B) : Prop :=
  ∀ b : B, ∃ e : Trivialization unitInterval p, b ∈ e.baseSet
