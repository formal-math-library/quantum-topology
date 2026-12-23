import Mathlib.Topology.Category.TopCat.Basic

/-!
# The configuration space of maps

For a set `I` and a topological space `M`, the configuration space `Conf(I; M)` is the space of
injective maps `I → M`, a subspace of the product `M^I`.
-/

universe u v

namespace TopCat

/-- The configuration space `Conf(I; M)` of maps from `I` to `M`: the set of injective functions
`I → M`, with the subspace topology inherited from the product topology on the set `M^I` of all
functions `I → M`. The source takes a finite set `I` and a topological manifold `M`; here `I` is
any type and `M` any topological space.
See more: lurie-ha p.761
See more: may-geometry-iterated-loop-spaces p.22
See more: ayala-francis-primer p.35
See more: lurie-ha p.761 -/
def configurationSpace (I : Type u) (M : Type v) [TopologicalSpace M] : TopCat.{max u v} :=
  @TopCat.of {f : I → M // Function.Injective f}
    (TopologicalSpace.induced Subtype.val Pi.topologicalSpace)

end TopCat
