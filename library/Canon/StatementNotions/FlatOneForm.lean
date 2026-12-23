import Mathlib.Algebra.Lie.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Flat one-forms with values in a Lie algebra

## Main definition

* `StatementNotions.IsFlatOneForm 𝕜 Ω`: the one-form `Ω` on an open set is smooth and satisfies the
  Maurer–Cartan equation `dΩ + ½ [Ω ∧ Ω] = 0`.
-/

open scoped ContDiff

namespace StatementNotions

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] {E L : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [LieRing L] [LieAlgebra 𝕜 L]

/-- The one-form `Ω` on an open subset of a normed space `E`, with values in a Lie algebra `L`, is
**flat**: it is smooth and its curvature `dΩ + ½ [Ω ∧ Ω]` vanishes.  On vectors `u`, `v` the
curvature is `∂ᵤ Ω(v) - ∂ᵥ Ω(u) + [Ω(u), Ω(v)]`.

The Lie algebra has no topology.  The form is a sum of smooth scalar forms `f i` times elements
`T i` of `L`, as every smooth form with values in a finite-dimensional Lie algebra is, and the
derivatives are those of the `f i`.

See more: standard textbooks
Convention: the curvature of `Ω` is that of the connection `d + Ω`, so a form `g⁻¹ dg` is flat; over the complex numbers the form is holomorphic. -/
def IsFlatOneForm {p : E → Prop} (Ω : {z // p z} → E → L) : Prop :=
  IsOpen {z | p z} ∧ ∃ (m : ℕ) (T : Fin m → L) (f : Fin m → E → E →L[𝕜] 𝕜),
    (∀ i, ContDiffOn 𝕜 ∞ (f i) {z | p z}) ∧ ∀ (z : {z // p z}) (u v : E),
      Ω z u = ∑ i, f i z u • T i ∧
        ∑ i, (fderiv 𝕜 (f i) z u v - fderiv 𝕜 (f i) z v u) • T i + ⁅Ω z u, Ω z v⁆ = 0

end StatementNotions
