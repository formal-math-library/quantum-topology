import Canon.Other.Proofs.Manifold.Hyperbolic.Space
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Hyperbolic three-manifolds

A complete hyperbolic structure on a space is recorded by a group of isometries of hyperbolic
three-space, acting freely and properly discontinuously, whose quotient is the space.
-/

noncomputable section

namespace Canon

open UpperHalfSpace3

/-- `Γ` uniformizes `X`: it is a group of isometries of hyperbolic three-space that acts freely
and properly discontinuously, and `X` is homeomorphic to the orbit space `H³/Γ`. The quotient map
is then a covering, so the hyperbolic metric gives `X` a complete hyperbolic structure.

-/
structure IsUniformizingGroup (Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3))
    (X : Type*) [TopologicalSpace X] : Prop where
  properlyDiscontinuous : ProperlyDiscontinuousSMul Γ UpperHalfSpace3
  eq_one_of_smul_eq : ∀ (γ : Γ) (p : UpperHalfSpace3), γ • p = p → γ = 1
  nonempty_homeomorph : Nonempty (X ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3)

/-- A space is a hyperbolic three-manifold when it carries a complete hyperbolic structure, that
is, when some group uniformizes it: it is the quotient of hyperbolic three-space by a free and
properly discontinuous group of isometries. For a manifold with boundary the predicate is to be
applied to the interior.

-/
def IsHyperbolicThreeManifold (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3), IsUniformizingGroup Γ X

end Canon
