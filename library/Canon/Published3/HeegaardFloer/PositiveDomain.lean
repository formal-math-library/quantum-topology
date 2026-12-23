/-
Positive domains of Heegaard diagrams and multi-diagrams.
-/
import Mathlib.Topology.Connected.Basic

/-!
# Positive domains

The attaching circles of a Heegaard diagram, or of a multi-diagram with any number of families of
circles, cut the surface into regions, and a domain has an integer multiplicity on every region. The
domain of a holomorphic polygon has no negative multiplicity.

## Main definitions

* `Published3.IsPositiveDomain C φ`: the function `φ` on the surface is a positive domain for the
  circles with the points `C`.
-/

namespace Published3

/-- Let `C` be the set of all points on the attaching circles of a Heegaard diagram or multi-diagram
on the surface `S`.  The function `φ` is a **positive domain**: it has one value on every region,
that is, on every connected component of `S` without `C`, and these values, the multiplicities of
the domain, are not negative.

See more: sarkar-wang-algorithm-heegaard-floer p.3 ; ozsvath-szabo-holomorphic-disks p.65
Convention: a domain is a function of which only the values off the circles count; any number of families of circles, as in the multi-diagrams of the second source, and no condition on the boundary of the domain. -/
def IsPositiveDomain {S : Type*} [TopologicalSpace S] (C : Set S) (φ : S → ℤ) : Prop :=
  ∀ x ∉ C, 0 ≤ φ x ∧ ∀ y ∈ connectedComponentIn Cᶜ x, φ y = φ x

end Published3
