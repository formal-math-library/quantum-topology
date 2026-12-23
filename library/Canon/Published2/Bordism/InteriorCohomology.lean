/-
Cohomology classes of a bordism that vanish on the boundary.
-/
import Canon.AlgebraicTopology.SingularCohomology
import Canon.Published2.Bordism.BoundaryInclusion

/-!
# The classes of a bordism that vanish on the boundary

The real cohomology classes of a compact manifold `S` with boundary that restrict to zero on the
boundary are the image of the cohomology relative to the boundary.  For a surface and classes of
degree one, the cup product pairing is defined and nondegenerate on this subspace, which is why a
Lagrangian subspace of a surface with boundary is taken there.

## Main definitions

* `Published2.Bordism.interiorCohomology S n`: the classes of degree `n` of the bordism `S` that
  vanish on the boundary.
* `Published2.Bordism.supportedClasses S n A`: those which also vanish off the set `A`.
-/

noncomputable section

namespace Published2.Bordism

open AlgebraicTopology BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- The **interior cohomology** of the bordism `S` in degree `n`: the real cohomology classes of
`S` whose restriction to the boundary is zero, the kernel of `H^n(S; ℝ) → H^n(∂S; ℝ)`.  By the
exact sequence of the pair it is the image of the relative cohomology `H^n(S, ∂S; ℝ)`.

See more: cmr-classical-bv-theories p.38 ; cmr-classical-bv-theories p.39 -/
def interiorCohomology (S : BordismB M N) (n : ℕ) :
    Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ n) :=
  LinearMap.ker (singularCohomologyB.map ℝ ℝ n (boundaryInclusion S))

/-- The classes of the interior cohomology of the bordism `S` in degree `n` that are **supported**
in the set `A`: their restriction to the complement of `A` is zero.  For a union `A` of connected
components of `S` they are the interior cohomology of this part of `S`.

See more: standard textbooks
Convention: a class is supported in a set when it restricts to zero on the complement of the set. -/
def supportedClasses (S : BordismB M N) (n : ℕ) (A : Set S.carrier) :
    Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ n) :=
  interiorCohomology S n ⊓
    LinearMap.ker (singularCohomologyB.map ℝ ℝ n ((ContinuousMap.id S.carrier).restrict Aᶜ))

end Published2.Bordism
