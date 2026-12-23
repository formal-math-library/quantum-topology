/-
The partition function of a shaped triangulation as a tempered distribution.
-/
import Canon.QuantumTeichmuller.PartitionFunction

/-!
# Partition functions as tempered distributions

The integral that defines the partition function of a shaped triangulation need not converge
absolutely.  As a distribution in the variables of the boundary faces it is the limit of the
integrals damped by Gaussians of the face variables.

## Main definitions

* `StatementNotions.IsPartitionDistribution b α Z`: the tempered distribution `Z` is the partition
  function of the shaped triangulation `α` at the parameter `b`.
-/

open Filter MeasureTheory QuantumTeichmuller QuantumTeichmuller.OrderedTriangulation
open scoped SchwartzMap Topology

namespace StatementNotions

variable {X : OrderedTriangulation}

/-- The tempered distribution `Z` in the variables of the boundary faces **is the partition
function** `Z_ℏ(X)` of the shaped triangulation at the parameter `b`, with `ℏ = (b + b⁻¹) ^ (-2)`:
the delta factors of the tetrahedra are independent, so that their product is defined, and for every
test function `φ` the integrals over all face variables of the product of the tetrahedral weights
with `φ`, damped by `exp (-ε ∑ x²)`, tend to `Z φ` as `ε` tends to `0` from above.

See more: andersen-kashaev-tqft-quantum-teichmuller p.11
See more: andersen-kashaev-tqft-quantum-teichmuller p.23
Convention: the integral of the product of distributions is read as the limit of damped integrals, which converge absolutely for `0 < re b` and `b + b⁻¹` real; it is the integral itself where that converges absolutely. -/
def IsPartitionDistribution (b : ℂ) (α : X.Shape) (Z : 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ) : Prop :=
  Function.Surjective X.faceForms ∧ ∀ φ : 𝓢(X.BoundaryFace → ℝ, ℂ), Tendsto (fun ε : ℝ =>
    ∫ x, α.integrand b x * φ (X.boundaryValues x) * gaussianDamping ε x ∂X.constraintMeasure)
    (𝓝[>] 0) (𝓝 (Z φ))

end StatementNotions
