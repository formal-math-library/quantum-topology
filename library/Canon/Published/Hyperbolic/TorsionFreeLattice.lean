/-
Torsion-free lattices in the isometry group of hyperbolic space.
-/
import Canon.Hyperbolic.HyperbolicManifold
import Canon.MeasureTheory.FiniteCovolume
import Canon.Topology.MetricSpace.IsometryTopology
import Mathlib.GroupTheory.OrderOfElement

/-!
# Torsion-free lattices of hyperbolic isometries

A lattice in the group of the isometries of hyperbolic space is a discrete subgroup of finite
covolume. If it has no torsion, it acts freely, and its orbit space is a complete hyperbolic
manifold of finite volume.

## Main definitions

* `Published.Hyperbolic.IsTorsionFreeLattice Γ`: the group `Γ` of isometries of hyperbolic space of
  dimension `n + 1` is a torsion-free lattice.
-/

open Hyperbolic

namespace Published.Hyperbolic

variable {n : ℕ}

/-- The group `Γ` of isometries of hyperbolic space is a torsion-free lattice in the group of all
isometries: it is discrete, it has finite covolume, and only its identity has finite order.

See more: simpson-1992-higgs-local-systems p.50 ; milne-intro-shimura-varieties p.33
Convention: the isometries have the compact-open topology and may reverse the orientation. -/
structure IsTorsionFreeLattice (Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)) : Prop where
  /-- The group is discrete. -/
  discreteTopology :
    letI := IsometryEquiv.compactOpenTopology (HalfSpaceModel n) (HalfSpaceModel n)
    DiscreteTopology Γ
  /-- The group has finite covolume. -/
  hasFiniteCovolume :
    letI := IsometryEquiv.compactOpenTopology (HalfSpaceModel n) (HalfSpaceModel n)
    Γ.HasFiniteCovolume
  /-- The group has no torsion. -/
  eq_one_of_isOfFinOrder : ∀ γ ∈ Γ, IsOfFinOrder γ → γ = 1

end Published.Hyperbolic
