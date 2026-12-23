/-
The resolvent of a partially defined operator and operators with compact resolvent.
-/
import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Operators with compact resolvent

An unbounded operator `T` in a normed space `H` is a linear map from a subspace of `H`, its domain,
to `H`. For a scalar `c` outside the spectrum the operator `T - c` has a bounded inverse.

* `Published3.IsResolvent T c R`: the bounded operator `R` is the inverse of `T - c`.
* `Published3.HasCompactResolvent T`: the operator `T` has a compact resolvent.
-/

namespace Published3

variable {𝕜 H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- The bounded operator `R` on the normed space `H` is the **resolvent** `(T - c)⁻¹` of the
partially defined operator `T` at the scalar `c`: it maps `H` to the domain of `T`, and there it is
inverse to `T - c`. The scalar `c` lies outside the spectrum of `T` when there is such an `R`.

See more: bohn-intro-sw-3-manifolds p.126 -/
def IsResolvent (T : H →ₗ.[𝕜] H) (c : 𝕜) (R : H →L[𝕜] H) : Prop :=
  (∀ y, ∃ hy : R y ∈ T.domain, T ⟨R y, hy⟩ - c • R y = y) ∧
    ∀ x : T.domain, R (T x - c • (x : H)) = x

/-- The partially defined operator `T` in the normed space `H` has **compact resolvent**: for some
scalar `c` the inverse `(T - c)⁻¹` is a compact operator on `H`. Then it is compact for every `c`
outside the spectrum.

See more: bohn-intro-sw-3-manifolds p.126
Convention: one scalar is asked for, which gives all of them; the scalars may be real. -/
def HasCompactResolvent (T : H →ₗ.[𝕜] H) : Prop :=
  ∃ (c : 𝕜) (R : H →L[𝕜] H), IsResolvent T c R ∧ IsCompactOperator R

end Published3
