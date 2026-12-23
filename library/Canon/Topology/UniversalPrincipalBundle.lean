import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.FiberBundle.Trivialization
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.PartitionOfUnity

/-!
# Universal principal bundles

A bundle `ξ : Y → B` with fibre a topological group `G` acting on `Y` is a principal `G`-bundle
in the numerable sense when the base has a numerable open cover by sets over which `ξ` is
trivialised equivariantly, the action is free, and `ξ` is the quotient map onto the orbit space.
It is universal when moreover the total space `Y` is contractible. The base of a universal
principal `G`-bundle is a classifying space `BG`.

## Main definitions

* `IsUniversalPrincipalBundle G ξ`: the map `ξ` is a universal principal `G`-bundle.
-/

universe u v w

/-- The map `ξ : Y → B` is a universal principal `G`-bundle for the action of `G` on `Y`:

* the base `B` has a numerable open cover by sets `U` over each of which there is a local
  trivialisation `ξ ⁻¹' U ≃ U × G` of `ξ` that is a map of right `G`-spaces, the group acting on
  `U × G` by right multiplication on the second factor; the cover consists of the base sets of
  a family `e` of local trivialisations, and it is numerable: there is a locally finite
  partition of unity `ρ` on `B` with the closure of the support of `ρ i` inside the base set of
  `e i`;
* `G` acts freely on `Y`;
* `B` is the orbit space of `Y` and `ξ` is the quotient map: two points of `Y` have the same
  image exactly when they lie in one orbit, and `ξ` is a topological quotient map;
* the total space `Y` is contractible.

The first three conditions say that `ξ` is a principal `G`-bundle with a numerable trivialising
cover.

See more: standard textbooks
Convention: the right action y · g of the group on the total space is written as the left action g⁻¹ • y; the numerable cover is indexed by a type in the universe of the base. -/
def IsUniversalPrincipalBundle (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Y : Type w} {B : Type v} [TopologicalSpace Y] [TopologicalSpace B] [MulAction G Y]
    (ξ : Y → B) : Prop :=
  (∃ (ι : Type v) (ρ : PartitionOfUnity ι B) (e : ι → Bundle.Trivialization G ξ),
      ∀ i, tsupport (ρ i) ⊆ (e i).baseSet ∧ ∀ y ∈ (e i).source, ∀ g : G,
        g • y ∈ (e i).source ∧ e i (g • y) = ((e i y).1, (e i y).2 * g⁻¹)) ∧
    (∀ (g : G) (y : Y), g • y = y → g = 1) ∧
    (∀ y y' : Y, ξ y = ξ y' ↔ ∃ g : G, g • y = y') ∧ Topology.IsQuotientMap ξ ∧
    ContractibleSpace Y
