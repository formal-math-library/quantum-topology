/-
The path integral of untwisted finite gauge theory over a manifold with boundary.
-/
import Canon.FiniteGauge.RelativeBundle
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.CategoryTheory.Conj
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The relative partition function of untwisted finite gauge theory

For a manifold with boundary the path integral of the gauge theory with a finite group is a function
of the bundle on the boundary: its value is the number of the bundles on the manifold whose
restriction is identified with the given one, each counted with the inverse of the order of its
automorphism group.

## Main definitions

* `Published3.FiniteGauge.relativePartitionFunction f Q`: this value at the bundle `Q`, for the
  inclusion `f` of the boundary.
-/

universe u v

namespace Published3.FiniteGauge

open CategoryTheory _root_.FiniteGauge

variable {Γ : Type v} [Group Γ] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The path integral `Z_X(Q)` of the untwisted gauge theory with the finite group `Γ` over a
manifold `X` with boundary, at a principal `Γ`-bundle `Q` over the boundary: the sum of
`1 / #Aut (P, θ)` over the isomorphism classes of the principal `Γ`-bundles `P` over `X` with an
isomorphism `θ` from the restriction of `P` to `Q`.

See more: freed-quinn-finite-gauge-group p.11
See more: freed-quinn-finite-gauge-group p.9
Convention: the boundary with its inclusion is any space `Y` with a continuous map `f : Y → X`; outside finite groups and compact manifolds a pair with infinitely many automorphisms counts 0, and so does the sum if infinitely many classes count. -/
noncomputable def relativePartitionFunction (f : C(Y, X)) (Q : PrincipalBundleB Γ Y) : ℚ :=
  ∑ᶠ c : Quotient (isIsomorphicSetoid (RelativeBundle f Q)), 1 / (Nat.card (Aut c.out) : ℚ)

end Published3.FiniteGauge
