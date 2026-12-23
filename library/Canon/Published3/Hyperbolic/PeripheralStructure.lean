import Canon.FundamentalGroup.Peripheral

/-!
# Groups that represent a peripheral structure

The boundary components of a 3-manifold determine conjugacy classes of subgroups of its fundamental
group, which are its peripheral structure.  The classes may be given by a family of groups that are
embedded in the fundamental group.  For a hyperbolic manifold whose ends are cusps these are the
groups of the cusps.

## Main definitions

* `Published3.Hyperbolic.IsPeripheralStructure φ`: the homomorphisms `φ i` to the fundamental group
  of a 3-manifold represent its peripheral structure.
-/

namespace Published3.Hyperbolic

/-- The groups `P i`, embedded in the fundamental group of the 3-manifold `N` by the homomorphisms
`φ i`, represent the **peripheral structure** of `N`.  That is the set of the conjugacy classes of
the subgroups that the boundary components of `N` determine; the groups stand for these classes, one
for each class.

See more: afw-3-manifold-groups p.22
Convention: the classes are given by a family of embedded groups; defined for every space `N` with a base point `x`, the source's case being a 3-manifold with incompressible boundary. -/
structure IsPeripheralStructure {N : Type*} [TopologicalSpace N] {x : N} {ι : Type*}
    {P : ι → Type*} [∀ i, Group (P i)] (φ : ∀ i, P i →* FundamentalGroup N x) : Prop where
  /-- The groups are embedded in the fundamental group. -/
  injective i : Function.Injective (φ i)
  /-- The image of each of them is in one of the classes. -/
  exists_mem i : ∃ C ∈ FundamentalGroup.peripheralStructureB 3 N x, (φ i).range ∈ C
  /-- Each class contains the image of exactly one of them. -/
  existsUnique C : C ∈ FundamentalGroup.peripheralStructureB 3 N x → ∃! i, (φ i).range ∈ C

end Published3.Hyperbolic
