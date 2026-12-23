/-
Groups that are torsion-free lattices in the isometry group of hyperbolic 3-space.
-/
import Canon.Hyperbolic.ManifoldSpace

/-!
# Groups of hyperbolic 3-manifolds of finite volume

## Main definition

* `Published3.Hyperbolic.IsLatticeGroup G`: the group `G` is the group of a complete hyperbolic
  3-manifold of finite volume.
-/

namespace Published3.Hyperbolic

open _root_.Hyperbolic

/-- The group `G` is a **torsion-free lattice** in the isometry group of hyperbolic 3-space: it is
isomorphic to the group `Γ` of a complete hyperbolic 3-manifold `H³/Γ` of finite volume.  In other
words, `G` is the fundamental group of such a manifold.

See more: standard textbooks
Convention: the lattice is given up to isomorphism of groups, and its elements may reverse the orientation. -/
def IsLatticeGroup (G : Type*) [Group G] : Prop :=
  ∃ M : FiniteVolumeManifold, Nonempty (G ≃* M.hyperbolicStructure.Γ)

end Published3.Hyperbolic
