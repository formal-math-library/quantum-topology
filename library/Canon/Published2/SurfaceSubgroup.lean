/-
Groups with a surface subgroup.
-/
import Canon.Surface.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Surface subgroups

A surface group is the fundamental group of a closed orientable surface other than the sphere.
Gromov asked which groups contain one; Kahn and Markovic proved that the fundamental groups of
closed hyperbolic 3-manifolds do.

## Main definition

* `Published2.HasSurfaceSubgroup G`: the group `G` has a surface subgroup.
-/

namespace Published2

/-- The group `G` **has a surface subgroup**: for some `g ≥ 1`, the fundamental group of a closed
orientable surface of genus `g` is isomorphic to a subgroup of `G`.

See more: afw-3-manifold-groups p.48 -/
def HasSurfaceSubgroup (G : Type*) [Group G] : Prop :=
  ∃ (S : Type) (_ : TopologicalSpace S) (x : S) (g : ℕ) (f : FundamentalGroup S x →* G),
    1 ≤ g ∧ Surface.IsOfType S g 0 0 ∧ Function.Injective f

end Published2
