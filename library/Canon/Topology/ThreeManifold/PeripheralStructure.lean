/-
Isomorphisms of fundamental groups that respect the peripheral structures.
-/
import Canon.FundamentalGroup.Peripheral

/-!
# Isomorphisms respecting the peripheral structure

The peripheral structure of a 3-manifold `N` with boundary, at a base point `y₀`, is the set
`FundamentalGroup.peripheralStructureB 3 N y₀` of the conjugacy classes of subgroups of
`π₁(N, y₀)` that the boundary components of `N` determine.  An isomorphism
`φ : π₁(N, y₀) ≃* π₁(M, x₀)` acts on sets of subgroups by taking images, and so sends a
conjugacy class of subgroups of `π₁(N, y₀)` to a conjugacy class of subgroups of `π₁(M, x₀)`.

## Main definitions

* `MulEquiv.RespectsPeripheralStructure`: the isomorphism `φ` matches the classes of the
  peripheral structure of `N` bijectively with those of the peripheral structure of `M`.
-/

/-- The isomorphism `φ : π₁(N, y₀) ≃* π₁(M, x₀)` *respects the peripheral structures* of the
3-manifolds `N` and `M`: the image under `φ` of every conjugacy class of subgroups in the
peripheral structure of `N` is a class in the peripheral structure of `M`, and the map from the
classes of `N` to the classes of `M` obtained in this way is a bijection.

The image of a class `C` is the set of the subgroups `φ(H)` for `H` in `C`.

See more: afw-3-manifold-groups p.22
See more: afw-3-manifold-groups p.23
Convention: `N` and `M` are arbitrary spaces, read as 3-manifolds with boundary through `FundamentalGroup.peripheralStructureB 3`; the source's 3-manifolds have incompressible boundary, which is not asked here. -/
def MulEquiv.RespectsPeripheralStructure {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]
    {y₀ : N} {x₀ : M} (φ : FundamentalGroup N y₀ ≃* FundamentalGroup M x₀) : Prop :=
  Set.BijOn (Set.image (Subgroup.map φ.toMonoidHom))
    (FundamentalGroup.peripheralStructureB 3 N y₀) (FundamentalGroup.peripheralStructureB 3 M x₀)
