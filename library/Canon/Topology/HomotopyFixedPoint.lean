import Canon.Topology.MilnorJoin
import Mathlib.Topology.CompactOpen

/-!
# Homotopy fixed points of a topological group acting on a space

For a topological group `G` acting continuously on a space `X`, the homotopy fixed point space
`X^{hG}` is the space `Top^G(EG, X)` of the `G`-equivariant maps from a universal free `G`-space
`EG` to `X`, a subspace of the space of all maps from `EG` to `X`. The fixed points of `X` are
the constant maps among them.

## Main definitions

* `MulAction.homotopyFixedPoints G X`: the space of the equivariant maps from Milnor's infinite
  join of `G` to `X`, a subspace of the space `C(MilnorJoin G, X)` of maps with the compact-open
  topology.
-/

universe u v

namespace MulAction

/-- The homotopy fixed point space `X^{hG}` of a topological group `G` acting continuously on a
space `X`: the space `Top^G(EG, X)` of the continuous maps `f : EG → X` that are `G`-equivariant,
`f (g • e) = g • f e`, with the topology of a subspace of the space of all continuous maps from
`EG` to `X`. Here `EG` is Milnor's infinite join of `G`, a contractible space on which `G` acts
freely and whose projection to the orbit space is a principal `G`-bundle.

Original citation: Riehl (2014), Categorical homotopy theory, p.89.
See more: Lurie, On the classification of topological field theories, arXiv:0905.0465, Definition
2.4.23; Lawson, An introduction to Bousfield localization, arXiv:2002.03888
See more: Lurie, On the classification of topological field theories, arXiv:0905.0465, Definition
2.4.23; Lawson, An introduction to Bousfield localization, arXiv:2002.03888
See more: schwede-symmetric-spectra p.432
Original citation: Riehl (2014), Categorical homotopy theory, p.131.
See more: Lurie, On the classification of topological field theories, arXiv:0905.0465, Definition
2.4.23; Lawson, An introduction to Bousfield localization, arXiv:2002.03888
See more: schwede-symmetric-spectra p.432
Convention: EG is Milnor's infinite join of G; the maps from EG to X carry the compact-open topology, not made compactly generated, and the equivariant ones the topology induced from it. -/
def homotopyFixedPoints (G : Type u) (X : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] :
    TopCat.{max u v} :=
  @TopCat.of {f : C(MilnorJoin G, X) // ∀ (g : G) (e : MilnorJoin G), f (g • e) = g • f e}
    (TopologicalSpace.induced Subtype.val ContinuousMap.compactOpen)

end MulAction
