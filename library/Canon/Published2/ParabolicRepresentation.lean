/-
Representations of the group of a punctured surface in `SL(2, ℂ)` that are parabolic at the
punctures.
-/
import Canon.FundamentalGroup.FreeLoop
import Canon.Surface.Peripheral
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Representations parabolic at the punctures

The holonomy of a complete hyperbolic structure of finite area on a punctured surface sends a loop
round a puncture to a parabolic isometry of the plane, whose lifts to `SL(2, ℝ)` have the trace `2`
or `-2`.  The holonomy has lifts to `SL(2, ℝ)` with the trace `-2` at every puncture.

## Main definitions

* `Published2.IsParabolicAtPunctures ρ`: the trace of `ρ` at the loops round the punctures is `-2`.
-/

open scoped MatrixGroups

namespace Published2

/-- The representation `ρ` of the fundamental group of the punctured surface `S` in `SL(2, ℂ)` is
**parabolic at the punctures**, with the sign of a spin lift: it has the trace `-2` at every element
of the group that is freely homotopic to a simple closed curve `f` once round a puncture
(`Surface.IsPeripheralLoop`).

See more: standard notion (relative representation varieties with parabolic boundary traces)
Convention: only the trace is asked, so that a loop round a puncture may also go to the matrix `-1`. -/
def IsParabolicAtPunctures {S : Type*} [TopologicalSpace S] {x₀ : S}
    (ρ : FundamentalGroup S x₀ →* SL(2, ℂ)) : Prop :=
  ∀ f : C(Circle, S), Function.Injective f → Surface.IsPeripheralLoop (Set.range f) →
    ∀ γ, FundamentalGroup.RepresentsLoop γ f → (ρ γ).1.trace = -2

end Published2
