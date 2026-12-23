import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.Data.Real.Basic

/-!
# Root planes

The Lie algebra of a maximal torus of a compact Lie group acts by the bracket on the Lie algebra of
the group. The latter is the sum of the former and of planes on which the torus acts by rotations.
-/

namespace Published2.RootPlane

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- A *root plane* (real root space) of the Lie algebra `L` of a compact Lie group with respect to
the Lie algebra `t` of a maximal torus: an irreducible subspace for the action of `t` on `L` by the
bracket on which this action is not zero.

Original citation: Bröcker, tom Dieck, Representations of Compact Lie Groups.
See more: Morgan, Lie Groups, Fall 2025, Lecture VII: Compact Lie Groups, Maximal Tori, and Weyl Groups,
Theorem 3.5
Convention: `t` is any subalgebra of a real Lie algebra. -/
structure IsRootPlane (t : LieSubalgebra ℝ L) (P : LieSubmodule ℝ t L) : Prop where
  /-- The subspace is irreducible. -/
  isIrreducible : LieModule.IsIrreducible ℝ t P
  /-- The action on it is not zero. -/
  not_isTrivial : ¬LieModule.IsTrivial t P

end Published2.RootPlane
