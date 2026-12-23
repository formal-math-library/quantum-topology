import Mathlib.Topology.Continuous

/-!
# Continuous functions, by open preimages

The textbook definition of continuity of a function between topological spaces, stated directly
with preimages of open sets. `Sanity.lean` proves that it is Mathlib's `Continuous`.
-/

/-- A function `p : X → Y` between topological spaces is continuous when the preimage
`p ⁻¹' U = {x | p x ∈ U}` of every open subset `U` of `Y` is an open subset of `X`.
See more: standard textbooks -/
def IsContinuousFunction {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (p : X → Y) :
    Prop :=
  ∀ U : Set Y, IsOpen U → IsOpen (p ⁻¹' U)
