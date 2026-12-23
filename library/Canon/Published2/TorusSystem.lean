/-
Systems of incompressible tori in 3-manifolds.
-/
import Canon.Manifold3.Incompressible
import Canon.Manifold3.TwoSided

/-!
# Systems of tori

A compact irreducible 3-manifold is cut along finitely many disjoint incompressible tori into pieces
that are Seifert fibred or hyperbolic.  This file has the families of tori along which one cuts,
without a condition on the pieces.

## Main definitions

* `Published2.TorusSystem.IsTorusSystem 𝒯`: the members of `𝒯` are finitely many disjoint two-sided
  incompressible tori.
-/

namespace Published2.TorusSystem

/-- The family `𝒯` of subsets of the 3-manifold `M` is a **system of incompressible tori**: it is
finite, its members are pairwise disjoint, and every member is an embedded torus that is two-sided
and incompressible in `M`.  The family may be empty.

See more: afw-3-manifold-groups p.13
Convention: the tori are two-sided, which is automatic for tame tori in an orientable 3-manifold, as in the source; so they lie in the interior. -/
def IsTorusSystem {M : Type*} [TopologicalSpace M] (𝒯 : Set (Set M)) : Prop :=
  𝒯.Finite ∧ 𝒯.PairwiseDisjoint id ∧
    ∀ T ∈ 𝒯, Nonempty (T ≃ₜ Circle × Circle) ∧ Manifold3.IsTwoSided T ∧ Manifold3.IsIncompressible T

end Published2.TorusSystem
