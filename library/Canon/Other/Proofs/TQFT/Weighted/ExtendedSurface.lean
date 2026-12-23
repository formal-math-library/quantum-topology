import Canon.Other.Proofs.Lemmas.Manifold.LagrangianSum

/-!
# Surfaces with a Lagrangian

A closed oriented surface with a Lagrangian subspace of its first real cohomology is an object of
the weighted bordism category, on which topological field theories with a framing anomaly are
honest functors.

## Main definitions

* `Canon.ExtendedSurface`, with `empty` and `disjointUnion`.
-/

noncomputable section

namespace Canon

/-- A closed oriented surface with a Lagrangian subspace of its first real cohomology for the cup
product form.

-/
structure ExtendedSurface : Type 1 where
  /-- The underlying closed oriented surface. -/
  surface : ClosedOrientedManifold 2
  /-- The Lagrangian. -/
  lagrangian : Submodule ℝ (RealFirstCohomology surface.carrier)
  isLagrangian : IsLagrangian surface.cupForm lagrangian

namespace ExtendedSurface

/-- The empty surface with its only Lagrangian.
-/
@[reducible]
def empty : ExtendedSurface where
  surface := ClosedOrientedManifold.empty 2
  lagrangian := ⊤
  isLagrangian := by
    simp [IsLagrangian, Submodule.eq_top_iff', Subsingleton.elim _ (0 : RealFirstCohomology _)]

/-- The disjoint union, whose Lagrangian consists of the classes that restrict into the two given
ones.

-/
@[reducible]
def disjointUnion (S T : ExtendedSurface) : ExtendedSurface where
  surface := S.surface.disjointUnion T.surface
  lagrangian := S.lagrangian.comap (RealFirstCohomology.map inlMap) ⊓
    T.lagrangian.comap (RealFirstCohomology.map inrMap)
  isLagrangian := ClosedOrientedManifold.isLagrangian_disjointUnion S.isLagrangian T.isLagrangian

end ExtendedSurface

end Canon

end
