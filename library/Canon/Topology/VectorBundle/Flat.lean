import Mathlib.Topology.VectorBundle.Basic


open Filter Topology

structure FlatVectorBundleCore (R B F ι : Type*) [NontriviallyNormedField R] [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace R F] extends VectorBundleCore R B F ι where
  eventually_coordChange_eq (i j : ι) (x : B) (hx : x ∈ baseSet i ∩ baseSet j) :
    ∀ᶠ y in 𝓝 x, coordChange i j y = coordChange i j x
