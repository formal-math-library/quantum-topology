import Canon.Topology.TwoSidedBar

/-!
# The Borel construction `EG ×_G X` on the bar construction of `G`

For a topological group `G` acting on a space `X`, the Borel construction, or homotopy orbit
space, is the orbit space of the diagonal action of `G` on `EG × X`, where `EG = E(G, ∗)` is
the geometric realization of the bar construction of `G` on a point, with `G` acting through
its first entry. For a one-point space `X` it is the classifying space `BG = EG / G`.

## Main definitions

* `MulAction.homotopyOrbitSpace G X`: the space `EG ×_G X = (EG × X) / G`, with
  `MulAction.homotopyOrbitSpace.mk`, the class of a pair.
-/

universe u

namespace MulAction

/-- The relation on `EG × X` whose classes are the orbits of the diagonal action of `G`: a pair
`(p, x)` is related to its translates `(g • p, g • x)`. -/
def homotopyOrbitSpace.Rel (G X : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulAction G X] (p q : (EG G).V × X) : Prop :=
  ∃ g : G, q = (TopCat.Hom.hom ((EG G).ρ g) p.1, g • p.2)

/-- The Borel construction `EG ×_G X`, or homotopy orbit space, of an action of a topological
group `G` on a space `X`: the orbit space `(EG × X) / G` of the diagonal action
`g • (p, x) = (g • p, g • x)` on the product of `X` with the space `EG = E(G, ∗)`, the
geometric realization of the bar construction of `G` on a point, on which `G` acts by left
multiplication on the first entry; it carries the quotient topology of the product topology.
For a one-point space `X` it is the classifying space `BG = EG / G`.
Convention: EG is `MulAction.EG`, the realization of the bar construction formed in compactly generated spaces; for a Lie group G these are the product topologies of the source, the spaces G^(n+1) × Δ^n being locally compact Hausdorff. G is any topological group, and the action on X need not be continuous.
See more: dugger-hocolim-primer p.15
See more: dugger-hocolim-primer p.14
See more: lurie-ec3 p.5 -/
def homotopyOrbitSpace (G X : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [MulAction G X] : TopCat.{u} :=
  TopCat.of (Quot (homotopyOrbitSpace.Rel G X))

/-- The class `[p, x]` in `EG ×_G X` of a pair. -/
def homotopyOrbitSpace.mk {G X : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [MulAction G X] (p : (EG G).V) (x : X) : homotopyOrbitSpace G X :=
  Quot.mk _ (p, x)

end MulAction
