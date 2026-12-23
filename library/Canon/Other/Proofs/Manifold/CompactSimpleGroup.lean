import Canon.Other.Proofs.Manifold.ChernSimonsGroup
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-!
# Compact simple simply connected Lie groups

The groups for which the quantum invariants and their asymptotic expansion are stated, given as
groups of special unitary matrices.
-/

noncomputable section

namespace Canon

attribute [local instance] LieRing.ofAssociativeRing

/-- `G` is a compact, simple, simply connected Lie group: a closed group of special unitary
matrices, so a compact Lie group, which is simply connected and has a simple Lie algebra.


-/
structure IsCompactSimpleSimplyConnected {N : ℕ}
    (G : ClosedSubgroup (Matrix.specialUnitaryGroup (Fin N) ℂ)) : Prop where
  /-- The group is simply connected. -/
  simplyConnectedSpace : SimplyConnectedSpace G.toSubgroup
  /-- The Lie algebra is simple. -/
  isSimple : LieAlgebra.IsSimple ℝ (matrixGroupLieAlgebra G.toSubgroup)

end Canon

end
