import Canon.Knot.Basic
import Canon.Lemmas.Knot.Isotopy

/-!
# Types of unoriented links

The type of an unoriented link is its class under isotopy, when the components are neither
numbered nor directed. This file collects the types of the links with at least one component.

## Main definitions

* `Published3.NonemptyUnorientedLinkType I M`: the set of the types of the unoriented links with
  at least one component in the manifold `M`.
-/

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- The set of the types of the unoriented links in the manifold `M` that have at least one
component. A member is a number `n + 1` of components together with a class of links with `n + 1`
components, two links being in one class when they are equivalent as unoriented links with
unnumbered components: isotopic after a relabelling of the components and a reversal of some of
them.

See more: cdm-vassiliev-book p.21
See more: cdm-vassiliev-book p.18 -/
def NonemptyUnorientedLinkType (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] : Type _ :=
  Σ n : ℕ, Quotient (⟨Knot.Link.UnorientedEquivalent (I := I) (M := M) (n := n + 1),
    Knot.Link.unorientedEquivalent_equivalence⟩ : Setoid (Knot.Link I M (n + 1)))

/-- The type of an unoriented link with `n + 1` components. -/
def NonemptyUnorientedLinkType.mk {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {n : ℕ} (L : Knot.Link I M (n + 1)) : NonemptyUnorientedLinkType I M :=
  ⟨n, Quotient.mk _ L⟩

end Published3
